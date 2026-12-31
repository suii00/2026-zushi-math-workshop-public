"""Use the same exit groups in the bound for matched large components."""

from pathlib import Path
from tempfile import TemporaryDirectory

from check_fan import children, cover, groups
from check_sync_b import source


def main():
    assert __debug__
    with TemporaryDirectory() as temp:
        rows = children(Path(temp), "matched", source(), "E")
        cover(groups(rows))


if __name__ == "__main__":
    main()
