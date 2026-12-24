#!/usr/bin/env python3
"""
p14d3_ledger_audit.py
Exhaustive reconstruction, verification, and LP weight-optimization audit
of the Euler Form 2 discharging ledger for delta(G) >= 3 planar girth >= 5 graphs
from sprint-p14/.
"""

import itertools
from fractions import Fraction


def canonical_cycle(seq):
    """Return canonical representation of a cyclic sequence under rotation + reflection."""
    n = len(seq)
    rots = []
    for s in (seq, seq[::-1]):
        for i in range(n):
            rots.append(tuple(s[i:] + s[:i]))
    return min(rots)


def audit_baseline_phase1():
    """
    Audit Phase 1 charges (ch_1) for all vertices d >= 3 and faces f >= 5
    under the sprint-p14/ Euler Form 2 baseline rules:
      ch_0(v) = 2*d(v) - 6
      ch_0(f) = d(f) - 6
    Rules:
      V1: Every 4-vertex sends 1/2 to each incident 5-face.
          If n_5(v) <= 3 (incident to a 6+-face), v keeps remaining >= 1/2
          and sends 1/2 to its unique (if any, since t_1(v) <= 1) incident (4,3^4)-5-face.
      V2: Every 5+-vertex v sends:
          - 1 to each incident (d(v), 3^4)-5-face
          - 1/2 to each other incident 5-face
          - and distributes its remaining surplus s(v) equally among all d(v) incident faces
            (or equivalently, check both 'all d(v) faces' and 'only n_5(v) 5-faces').
    """
    print("=" * 72)
    print("1. VERTEX PHASE-1 SURPLUS AUDIT (Euler Form 2: ch_0(v) = 2d - 6)")
    print("=" * 72)

    # Check d = 3, 4, 5, 6, 7, 8
    # Known bounds from sprint-p14:
    # d=4: t1 <= 1 (R7 + Bottleneck 2b)
    # d=5: t1 <= 2 (B1-strong)
    # d=6: t1 <= 4 (B1-6v: 4 consecutive forbidden => <= 4 total)
    # d>=7: t1 <= d (no bound needed)
    t1_max = {3: 0, 4: 1, 5: 2, 6: 4, 7: 7, 8: 8}

    for d in [3, 4, 5, 6, 7, 8]:
        ch0 = 2 * d - 6
        print(f"\nVertex d = {d}: ch_0 = {ch0}, t1_max = {t1_max[d]}")
        if d == 3:
            print("  Sends 0 everywhere; ch_1 = 0.")
            continue
        if d == 4:
            for n5 in range(5):
                for t1 in range(min(n5, t1_max[4]) + 1):
                    base = Fraction(n5, 2)
                    extra_to_light = Fraction(1, 2) if (n5 <= 3 and t1 == 1) else Fraction(0)
                    rem = ch0 - base - extra_to_light
                    assert rem >= 0
                    if n5 == 4 or (n5 <= 3 and t1 == 1) or n5 == 3:
                        print(f"  n5={n5}, t1={t1}: base_sent={base}, extra_light={extra_to_light}, rem={rem}")
        else:
            min_per_face_all = None
            min_per_5face = None
            worst_case = None
            for n5 in range(d + 1):
                for t1 in range(min(n5, t1_max[d]) + 1):
                    s_v = Fraction(ch0) - Fraction(t1) - Fraction(n5 - t1, 2)
                    assert s_v > 0, f"Negative/zero surplus at d={d}, n5={n5}, t1={t1}: {s_v}"
                    per_all = s_v / d
                    per_5 = (s_v / n5) if n5 > 0 else s_v
                    if min_per_face_all is None or per_all < min_per_face_all:
                        min_per_face_all = per_all
                        worst_case = (n5, t1, s_v)
                    if n5 > 0 and (min_per_5face is None or per_5 < min_per_5face):
                        min_per_5face = per_5
            print(f"  Min surplus s(v) = {worst_case[2]} (at n5={worst_case[0]}, t1={worst_case[1]})")
            print(f"  If split over all d={d} incident faces: min bonus per face = +{min_per_face_all}")
            print(f"  If split over n5 incident 5-faces:    min bonus per 5-face = +{min_per_5face}")

    print("\n" + "=" * 72)
    print("2. FACE PHASE-1 CHARGE AUDIT (5-faces, 6-faces, 7-faces)")
    print("=" * 72)

    # Represent vertex types by labels: '3', '4', '5', '6', '7+'
    # Min Phase-1 contribution to an incident 5-face:
    #   '3' -> 0
    #   '4' -> 1/2 (plus 1/2 extra to (4,3^4) if n5(v)<=3)
    #   '5' -> 1 + 1/10 = 11/10 to (5,3^4); 1/2 + 1/10 = 3/5 to other 5-faces; >= 1/10 to 6+-faces
    #   '6' -> 1 + 1/6  = 7/6   to (6,3^4); 1/2 + 1/6  = 2/3 to other 5-faces; >= 1/6  to 6+-faces
    #   '7+'-> 1 + 1/7  = 8/7   to (7+,3^4);1/2 + 1/7  = 9/14 to other 5-faces;>= 1/7  to 6+-faces
    degs = ['3', '4', '5', '6', '7+']
    min_bonus_5plus = {'5': Fraction(1, 10), '6': Fraction(1, 6), '7+': Fraction(1, 7)}

    # Enumerate all 5-faces up to dihedral symmetry
    seen5 = set()
    f5_types = []
    for seq in itertools.product(degs, repeat=5):
        c = canonical_cycle(seq)
        if c not in seen5:
            seen5.add(c)
            f5_types.append(c)

    print(f"\nTotal distinct 5-face degree patterns (with 3,4,5,6,7+): {len(f5_types)}")
    nonpos_5 = []
    low_pos_5 = []
    for c in sorted(f5_types):
        cnt3 = c.count('3')
        cnt4 = c.count('4')
        has5plus = [x for x in c if x in ('5', '6', '7+')]
        ch1_min = Fraction(-1)
        note = ""
        if c == ('3', '3', '3', '3', '3'):
            note = "KILLED by (R3)"
            ch1_min = Fraction(-1)
        elif cnt3 == 4 and cnt4 == 1:
            note = "NEEDY (-1/2) iff 4-vtx has n5=4; 0 if n5<=3"
            ch1_min = Fraction(-1, 2)
        elif cnt3 == 4 and len(has5plus) == 1:
            d_hi = has5plus[0]
            ch1_min = Fraction(0) + min_bonus_5plus[d_hi]
            note = f"({d_hi},3^4): strictly positive >= +{ch1_min}"
        else:
            # Every 4-vertex gives 1/2, every 5+-vertex gives 1/2 + min_bonus
            gain = Fraction(0)
            for x in c:
                if x == '4':
                    gain += Fraction(1, 2)
                elif x in ('5', '6', '7+'):
                    gain += Fraction(1, 2) + min_bonus_5plus[x]
            ch1_min = Fraction(-1) + gain
            note = "neutral" if ch1_min == 0 else f"positive >= +{ch1_min}"
        if ch1_min <= 0:
            nonpos_5.append((c, ch1_min, note))
        elif ch1_min < Fraction(1, 2):
            low_pos_5.append((c, ch1_min, note))

    print("\n5-faces with min ch_1 <= 0:")
    for c, ch, note in nonpos_5:
        print(f"  {c}: ch_1 = {ch}  [{note}]")

    print("\n5-faces with 0 < min ch_1 < 1/2 (LOW SURPLUS!):")
    for c, ch, note in low_pos_5:
        print(f"  {c}: min ch_1 = +{ch}  [{note}]")

    # Enumerate 6-faces with <= 2 5+-vertices (any 6-face with 5+-vertex gets >= +1/10 if split over all d faces)
    seen6 = set()
    f6_types = []
    for seq in itertools.product(['3', '4', '5+'], repeat=6):
        c = canonical_cycle(seq)
        if c not in seen6:
            seen6.add(c)
            f6_types.append(c)

    print(f"\nTotal 6-face patterns (3,4,5+): {len(f6_types)}")
    print("6-faces with ch_1 = 0 (no 5+-vertex, under V2 split over all d faces):")
    for c in sorted(f6_types):
        if '5+' not in c:
            if c == ('3',)*6:
                print(f"  {c}: ch_1 = 0  [KILLED by (R3-6)]")
            else:
                print(f"  {c}: ch_1 = 0  [neutral 6-face; note: if 4-vtx has n5<=3 & t1=0, vtx keeps >=+1/2]")


def audit_lp_rebalancing():
    """
    Test whether ANY linear rebalancing of discharging weights around the
    (5-vertex with t1=2) + (low-surplus (5,4,3,3,3)) + (4-neutral-neighbor (4,3^4))
    subsystem can avoid negative final charge!
    """
    print("\n" + "=" * 72)
    print("3. EXACT LP / CONSERVATION AUDIT FOR 'low-surplus (5,4,3,3,3)'")
    print("=" * 72)
    print("""
Consider the local subsystem S around a 5-vertex v5 with:
  - n5(v5) = 5: two (5,3^4)-faces A1, A2, and three (5,4,3,3,3)-faces B1, B2, B3.
  - Each Bi shares a (4,3)-edge with a needy (4,3^4)-face Fi (whose 4-vertex is ui).
  - The other two faces at each ui are neutral (4,3,4,3,3)-faces whose OTHER 4-vertices
    are surrounded by a Cairo sea of (4,3,4,3,3)-faces (and the remaining 3 edges of Fi
    also border neutral (4,3,4,3,3)-faces!).

Check total initial charge & external inflows into S = {v5, A1, A2, B1..B3, F1..F3, u1..u3}:
  - ch_0(v5) = +4
  - ch_0(ui) = +2 each -> +6 total for u1, u2, u3
  - ch_0(Ai) = -1 each -> -2 total
  - ch_0(Bi) = -1 each -> -3 total
  - ch_0(Fi) = -1 each -> -3 total
  - The 6 neutral (4,3,4,3,3)-faces incident to u1,u2,u3 (two per ui):
    each receives some w from ui and w' from its other 4-vertex (which can lie on
    its own needy (4,3^4), symmetric!). In a Cairo sea, by symmetry each (4,3,4,3,3)
    must receive at least 1/2 from ui (total w >= 1/2 * 6 = 3 across u1,u2,u3).
  - Net charge inside S after paying the 6 incident (4,3,4,3,3) faces (>= 3):
      4 + 6 - 2 - 3 - 3 - 3 = -1  (< 0!)
""")
    # Verify numerically with exact fractions:
    # Let:
    #   a = flow v5 -> (5,3^4)
    #   b = flow v5 -> (5,4,3,3,3)
    #   c = flow u_i -> (4,3^4)
    #   d = flow u_i -> (5,4,3,3,3)
    #   e = flow u_i -> (4,3,4,3,3)
    #   f = flow B_i -> F_i (face-to-face)
    # Constraints:
    #   v5 nonneg: 2a + 3b <= 4
    #   u_i nonneg: c + d + 2e <= 2
    #   A_i nonneg: -1 + a >= 0  => a >= 1
    #   (4,3,4,3,3) symmetric nonneg: -1 + 2e >= 0 => e >= 1/2
    #   B_i nonneg after sending f: -1 + b + d - f >= 0
    #   F_i nonneg after receiving f: -1 + c + f >= 0
    # Sum B_i + F_i nonneg: -2 + b + c + d >= 0 => b + c + d >= 2.
    # From 2a + 3b <= 4 and a >= 1 => b <= 2/3.
    # From c + d + 2e <= 2 and e >= 1/2 => c + d <= 1.
    # Therefore b + c + d <= 2/3 + 1 = 5/3 < 2!
    # Minimum deficit per (B_i, F_i) pair = 2 - 5/3 = 1/3!
    max_sum = Fraction(2, 3) + Fraction(1)
    print(f"Exact conservation bound: max(b + c + d) = {max_sum} < 2")
    print(f"Unavoidable deficit per (B_i, F_i) pair = {2 - max_sum} = 1/3!")
    print("Conclusion: NO LP rebalancing of vertex/face weights can eliminate low-surplus (5,4,3,3,3)")
    print("against 4-neutral-neighbor (4,3^4) without either:")
    print("  (i)  a new structural reduction killing (4,3^4) + 4 neutral + (5,4,3,3,3) (or v5 + B1..B3), OR")
    print("  (ii) proving an even tighter t_1(v5) <= 1? (Wait: t_1(v5)=2 is NOT reducible by 1-island/Type-2; let's check!)")


def audit_needy_434_surroundings():
    """
    Enumerate EVERY possible neighborhood of a needy (4,3^4)-5-face F = (v0, v1, v2, v3, v4)
    with deg(v0)=4, n5(v0)=4, deg(v1..v4)=3, ch_1(F) = -1/2!
    Let the 5 adjacent faces be:
      E1 across (v0, v1)  [(4,3)-edge]
      E2 across (v4, v0)  [(4,3)-edge]
      E3 across (v1, v2)  [(3,3)-edge]
      E4 across (v2, v3)  [(3,3)-edge]
      E5 across (v3, v4)  [(3,3)-edge]
    We classify every possible face type for E1..E5 and check which combinations
    can fail to deliver +1/2 to F.
    """
    print("\n" + "=" * 72)
    print("4. EXHAUSTIVE NEIGHBORHOOD AUDIT OF NEEDY (4,3^4)-5-FACE F")
    print("=" * 72)
    # Possible face types adjacent to F across a (4,3)-edge (remember v0 has n5(v0)=4, so NO 6+-face on E1 or E2!):
    # Also CANNOT be (4,3^4) (by R7), CANNOT be (5,3^4)/(6,3^4)/(7+,3^4) (since v0 has deg 4!),
    # CANNOT be (3^5) (deg(v0)=4).
    # So E1, E2 must be one of:
    e43_types = [
        "(4,4,3,3,3)",   # neutral (0)
        "(4,3,4,3,3)",   # neutral (0)
        "(4,4,4,3,3)",   # pos (+1/2)
        "(4,4,3,4,3)",   # pos (+1/2)
        "(5,4,3,3,3)",   # low-pos (>= +1/10)  [4 and 5 adj]
        "(5,3,4,3,3)",   # low-pos (>= +1/10)  [4 and 5 non-adj]
        "(5+,4+,...)",   # high-pos (>= +3/5)
        "(4,4,4,4+,3)",  # high-pos (>= +1)
    ]
    # Note: in (4,3,4,3,3), BOTH (4,3)-edges around v0: wait - if E1=(4,4,3,3,3),
    # then the edge of v0 shared with the 3rd face F_opp at v0 is a (4,4)-edge!
    # Look at test_wave6_r18_and_h16var.cpp lines 249-252:
    # By T4, F_opp CANNOT also be (4,4,3,3,3)! So F_opp is either (4,4,4,3,3)/(4,4,3,4,3)/(5+,4,...), or a 6+-face (impossible since n5(v0)=4!).
    print("Faces around v0 (n5(v0)=4): {F=(4,3^4), E1, F_opp, E2}, all 5-faces!")
    print("  - Neither E1 nor E2 can be (4,3^4) [R7], nor 6+-face [n5(v0)=4].")
    print("  - Neither F_opp can be (4,3^4) [Bottleneck 2b, t1(v0)<=1].")
    print("  - If E1=(4,4,3,3,3), shared edge (v0,w) with F_opp is (4,4)-edge,")
    print("    so F_opp != (4,4,3,3,3) [T4] => F_opp has >= +1/2 (e.g. (4,4,4,3,3) or (5,4,...))!")
    print("  - Wait: F_opp is NOT directly adjacent to F! Charge from F_opp to F would have to relay through E1=(4,4,3,3,3)!")
    print("    Check Config A / C1 / C3: F_opp=(4,4,4,3,3) + E1=(4,4,3,3,3)!")

    # Now check (3,3)-edges E3, E4, E5:
    # Possible faces across a (3,3)-edge:
    #   - (3^5) [R3] -> impossible
    #   - (3^6) [R3-6] -> impossible
    #   - (3^7) [R3-7] -> impossible
    #   - (4,3^4) -> needy (-1/2)! Creates (3,3)-adjacent (4,3^4) pair!
    #       Notice: on E3=(v1,v2) or E5=(v3,v4), the shared edge with E1/E2 is v1-x (or v4-y).
    #       On E4=(v2,v3), v2-x and v3-y are shared with E3, E5!
    #       Placements of the second (4,3^4)-face on E3=(v1,v2):
    #         Wait: if E3=(v1,v2,b,c,a) shares v1-a with E1=(v0,v1,a,...):
    #         If deg(a)=4: then E3 and F share a vertex? No, F=(v0,v1,v2,v3,v4), E1=(v0,v1,a,p,q), E3=(v1,v2,b,c,a).
    #         Here a is NOT on F, and E1 and E3 share edge (v1,a).
    #         Wait: in Placement 2a/2b/2c of sprint-p14, the TWO (4,3^4) faces are F1 and F2 sharing a (3,3)-edge!
    #         On E3=(v1,v2), F and E3 share (3,3)-edge (v1,v2)!
    #         Since v0 has deg 4 (on F), F's 4-vertex is ADJACENT to v1 (i.e. Placement 2a or 2b or 2c wrt edge (v1,v2))!
    #   - (4,4,3,3,3) or (4,3,4,3,3): neutral (0)
    #   - (4,4,4,3,3) or (4,4,3,4,3): pos (+1/2)
    #   - (5,3^4), (5,4,3,3,3), (5,3,4,3,3): low-pos (>= +1/10)
    #   - (6+,3^4), etc.: pos (>= +1/6 or +1/7)
    #   - 6-face with >=1 4-vertex and no 5+-vertex: neutral (0)
    #   - 6-face with >=1 5+-vertex: pos (>= +1/10)
    #   - 7+-face: ch_0(f) = d(f) - 6 >= +1 (if d(f)=7 and borders >=3 needy (4,3^4), deficit risk!)
    print("\n7+-face audit (CRITICAL CHECK):")
    for df in range(7, 14):
        ch0 = df - 6
        max_nonadj = df // 2
        # If (3,3)-adj (4,3^4) is NOT yet forbidden, up to df edges (or df-2 if >=1 4+-vtx):
        max_if_adj_allowed = df if df >= 8 else 5  # (3^7) killed by R3-7
        need_nonadj = Fraction(max_nonadj, 2)
        need_adj = Fraction(max_if_adj_allowed, 2)
        print(f"  d(f)={df:2d}: ch_0=+{ch0} | max non-adj needy={max_nonadj} (needs {need_nonadj}) | "
              f"max adj-allowed={max_if_adj_allowed} (needs {need_adj})")


def check_7face_deficit_detail():
    print("\n" + "=" * 72)
    print("5. 7+-FACE DEFICIT CHECK (PREVIOUSLY UNNOTICED IN sprint-p14!)")
    print("=" * 72)
    print("""
Look at the table above:
1. If each needy (4,3^4)-5-face takes +1/2 across a (3,3)-edge from an adjacent 7+-face:
   - d(f) = 7: ch_0 = +1.
     - Even if (3,3)-adjacent (4,3^4)-faces are COMPLETELY killed, a 7-face can still have
       3 mutually non-adjacent (3,3)-edges bordering needy (4,3^4)-5-faces!
       Wait: 3 * (1/2) = 1.5 > 1!
     - What if the 7-face is (4, 3^6) with 4-vertex at v6, and needy (4,3^4)-5-faces on
       edges (v0,v1), (v2,v3), (v4,v5)?
       Can (v0,v1), (v2,v3), (v4,v5) ALL be needy (4,3^4)-5-faces?
       Check: v0..v5 are all 3-vertices. The 3rd edges from v0, v1, v2, v3, v4, v5 go out of the 7-face.
       For (v0,v1), its 4-vertex is opposite (v0,v1); for (v2,v3), opposite (v2,v3); for (v4,v5), opposite (v4,v5).
       None of those 4-vertices need to coincide or touch! So YES, this configuration EXISTS locally!
     - AND if (3,3)-adjacent (4,3^4)-faces are NOT forbidden on consecutive edges of a 7-face
       (note: v1 has deg 3, so P1 on (v0,v1) and P2 on (v1,v2) share a (3,3)-edge (v1,x) where
       the 4-vertices of P1 and P2 are NOT v0 or v2, i.e. Placement 2c-i or 2c-ii/2b relative to (v1,x)!),
       then up to 5 edges of a (4,3^6)-7-face can border needy (4,3^4)-5-faces!
   - d(f) = 8: ch_0 = +2.
     - If no two consecutive edges border needy (4,3^4)-faces, max is 4 * (1/2) = 2 <= 2 (SAFE!).
     - If consecutive edges ARE allowed, (3^8)-8-face [NOT in sprint-p14!] can have 8 * (1/2) = 4 > 2,
       and (4,3^7)-8-face can have 6 * (1/2) = 3 > 2!
   - d(f) = 9: ch_0 = +3.
     - Non-adj: max 4 * (1/2) = 2 <= 3 (SAFE!). Adj-allowed: (3^9) up to 9 * (1/2) = 4.5 > 3.
   - d(f) = 10: ch_0 = +4.
     - Non-adj: max 5 * (1/2) = 2.5 <= 4 (SAFE!). Adj-allowed: (3^10) up to 5 > 4.
   - d(f) = 11: ch_0 = +5.
     - Non-adj: max 5 * (1/2) = 2.5 <= 5 (SAFE!). Adj-allowed: (3^11) up to 5.5 > 5.
   - d(f) >= 12: ALWAYS SAFE even if ALL edges border needy (4,3^4)-faces (df/2 <= df - 6)!

2. What if a 7-face only sends 1/3 (or 1/5 or 1/7) per (3,3)-edge instead of 1/2?
   - Then ANY needy (4,3^4)-5-face with 4 neutral neighbors and 1 7-face neighbor on a (3,3)-edge
     receives only 1/3 (or 1/5 or 1/7) < 1/2, leaving a deficit!
""")


if __name__ == "__main__":
    audit_baseline_phase1()
    audit_lp_rebalancing()
    audit_needy_434_surroundings()
    check_7face_deficit_detail()
