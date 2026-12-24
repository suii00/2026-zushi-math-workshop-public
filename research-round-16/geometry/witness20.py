"""Direct affine replay of an exact 20-overlap lower witness."""
from four_triples import OLD
from witness18 import distribution


def main():
    drop=(-3,1,1)
    new=((-4,4,1),(4,4,1),(0,-8,1),(-961,-961,158))
    points=(set(OLD)-{drop})|set(new)
    assert len(points)==24 and len(points & set(OLD))==20
    hist=distribution(points)
    assert hist[0][0]==1
    print("20 shared; minimum",hist[0][0],"number of lines",sum(n for _,n in hist),
          "imbalance distribution",hist)


if __name__=="__main__":
    main()
