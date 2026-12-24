"""Replay the sharp 16-old, eight-new general-position example."""
from audit_low_usefulness import OLD, OLD_SET
from seven_general15 import general_position
from witness18 import ADD, REMOVE, distribution


def main():
    keep = OLD_SET-REMOVE-{(-3,1,1),(-2,1,1)}
    extra = ADD | {(-5,2,2),(-9,5,2)}
    assert len(OLD)==21 and len(keep)==16 and len(extra)==8
    assert not extra & OLD_SET and general_position(tuple(extra))
    result = distribution(keep | extra)
    assert result[0][0]==2
    print("retained old points",len(keep),"new points in general position",len(extra))
    print("determined lines",sum(n for _,n in result),"imbalance distribution",result)


if __name__=="__main__":
    main()
