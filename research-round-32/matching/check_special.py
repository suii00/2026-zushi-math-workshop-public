"""SpecialPairs.md. Add the uncovered-target forest and the special pairs."""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_cover_pair import extend


def special(source):
    source = extend(source)

    def edit(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError("Unexpected base verifier near " + old)
        source = source.replace(old, new)

    edit("A,B,Z,F,K,H,NA", "A,B,Z,F,K,H,OUT,OL,AA,BB,ZZ,OA,NON,NA")
    edit("I,J,X,Y,V,NP", "I,J,X,Y,V,II,JJ,YY,NP")
    edit(
        "bool step(int g) {",
        """// A single score is the sum of the vertex weights modulo 4.
// Only its parity is tracked, so two scores have a known sum modulo 4.
void lattice(Table& z, int odd) {
    for (int k=0; k<N; ++k) if (z[k]!=missing) {
        int m=k<W ? 1 : 2;
        z[k]+=(m*odd-z[k]) & (2*m-1);
    }
}
bool step(int g) {""",
    )
    edit(
        "auto put=[&](int c,const Table& z) {",
        """auto put=[&](int c,Table z) {
        lattice(z,c==OL || c==OA);""",
    )
    edit(
        """if (c==A || c==B || c==F) assert(good(z));
        if (c==B || c==F) assert(z[1]>=4 || z[2]>=-4);""",
        """if (c==A || c==B || c==F || c==OUT || c==AA || c==BB)
            assert(good(z));""",
    )
    edit(
        "auto choose=[&](int c,const Choice& p) {",
        """auto choose=[&](int c,Choice p) {
        lattice(p.x,1);
        lattice(p.y,1);
        for (int& v:p.mix) if (v!=missing) v+=(2-v)&3;""",
    )
    edit("single[A].store(unmatched,g)", "single[AA].store(unmatched,g)")
    edit(
        "put(A,square());",
        """put(A,square());
        Table outside=leaf(true,false);
        outside[0]=outside[3]=-1;
        outside[1]=3;
        put(OL,outside);
        choose(II,Choice(i,b));
        choose(JJ,Choice(r,b));""",
    )
    edit(
        "    for (auto [left,right,out]:{Triple{A,Z,A}",
        """    for (const auto& [p,h]:part[II].members) if (g<0 || h==g-1)
        put(ZZ,p.close(b,r,0,4));
    for (const auto& [p,h]:part[YY].members) if (g<0 || h==g-1)
        put(AA,p.close(b,i,4,0));
    for (auto [left,right,out]:{Triple{A,Z,A}""",
    )
    edit(
        "{H,K,A},{Z,B,B},{Z,F,B}})",
        """{H,K,A},{Z,B,B},{Z,F,B},
         {AA,ZZ,AA},{ZZ,AA,BB},{ZZ,AA,ZZ},{BB,AA,BB},
         {OL,A,OA},{OA,A,OA},{OA,B,OA},{OA,F,OA},{OA,BB,OA},{OA,OUT,OA},
         {OL,B,OL},{OL,F,OL},{OL,OUT,OL},{OL,BB,OL},
         {OL,OL,NON},{OA,OL,OUT},{OL,OA,OUT},{OA,OA,OUT},
         {A,NON,A},{A,OUT,A},{A,BB,A},{B,OUT,B},{B,BB,B},{F,OUT,F},{F,BB,F},
         {Z,OUT,Z},{Z,BB,Z},{K,OUT,K},{Z,OUT,K},{Z,BB,K},{K,BB,K},
         {BB,A,BB},{ZZ,A,ZZ},{BB,B,BB},{ZZ,B,ZZ},{BB,F,BB},{ZZ,F,ZZ},
         {BB,OUT,BB},{ZZ,OUT,ZZ},{BB,BB,BB},{ZZ,BB,ZZ}})""",
    )
    edit(
        "{Y,F,Y}})",
        """{Y,F,Y},
         {I,OUT,I},{I,NON,I},{I,NON,V},{V,NON,V},{I,OUT,V},{I,BB,V},{I,BB,I},
         {J,OUT,J},{J,BB,J},{X,OUT,X},{X,BB,X},{Y,OUT,Y},{Y,BB,Y},
         {V,OUT,V},{V,BB,V},{II,ZZ,II},{JJ,AA,YY},{YY,AA,YY},
         {JJ,A,JJ},{YY,A,YY},{JJ,B,JJ},{YY,B,YY},{JJ,F,JJ},{YY,F,YY},
         {JJ,OUT,JJ},{YY,OUT,YY},{JJ,BB,JJ},{YY,BB,YY}})""",
    )
    edit(" | A B Z F K H", " | A B Z F K H OUT OL AA BB ZZ OA NON")
    edit(" | I J X Y V", " | I J X Y V II JJ YY")
    return source


def main():
    base = Path(__file__).resolve().parents[2] / "research-round-31/matching/check_quarter.cpp"
    with TemporaryDirectory() as name:
        driver = Path(name) / "special.cpp"
        driver.write_text(special(base.read_text(encoding="utf-8")), encoding="utf-8")
        exe = Path(name) / "special"
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, driver, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
