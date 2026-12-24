import Incidence15

namespace SixNew.Incidence

structure Candidate where
  removed : Deletion
  fixedNew : List Vec
  supports : List Vec
  witness : Vec
deriving Inhabited

def retainedOld (d : Deletion) := (indices.filter (retained d)).map fun i => old[i]!
def Candidate.base (r : Candidate) := retainedOld r.removed ++ r.fixedNew

def unequalAffine (p q : Vec) : Bool := p.x*q.z != q.x*p.z || p.y*q.z != q.y*p.z

def witnessPair (r : Candidate) : Bool :=
  r.base.any fun p => dot r.witness p == 0 && r.base.any fun q =>
    dot r.witness q == 0 && unequalAffine p q

def score (l : Vec) (ps : List Vec) : Int := (ps.map fun p => (dot l p).sign).sum

def supportsOK (r : Candidate) : Bool :=
  r.supports.length == 6 && r.supports.eraseDups.length == 6 &&
    r.supports.all (fun l => rich.contains l && 3 ≤ (retainedOld r.removed).countP (fun p => dot l p == 0)) &&
    r.fixedNew.all (fun p => 2 ≤ (through r.supports p).length) &&
    r.supports.all (fun l => (r.fixedNew.countP fun p => dot l p == 0) ≤ 2) &&
    (r.supports.map (fun l => 2 - r.fixedNew.countP (fun p => dot l p == 0))).sum == 6-r.fixedNew.length

def candidateOK (r : Candidate) : Bool :=
  let d := r.removed
  (d.a<d.b && d.b<d.c && d.c<21 && 5≤r.fixedNew.length && r.fixedNew.length≤6 &&
    r.base.eraseDups.length == r.base.length && r.fixedNew.all (fun p => !old.contains p) &&
    supportsOK r) &&
  ((r.base.all fun p => 0<p.z) &&
   ((r.witness.x != 0 || r.witness.y != 0) &&
    (witnessPair r && (score r.witness r.base).natAbs + (6-r.fixedNew.length) ≤ 2)))

end SixNew.Incidence
