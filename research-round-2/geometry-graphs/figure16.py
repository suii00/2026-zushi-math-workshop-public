"""Measure Figure 4's two outer cuts in the original PDF's embedded raster."""

from fractions import Fraction
from statistics import linear_regression
import sys

from pypdf import PdfReader


def main(pdf_path):
    page = PdfReader(pdf_path).pages[6]
    (figure,) = page.images
    raster = figure.image.convert("RGB")
    assert raster.size == (1013, 447)
    operations = page.get_contents().operations
    width, _, _, height, _, _ = next(
        matrix for (matrix, op), (_, next_op) in zip(operations, operations[1:])
        if op == b"cm" and next_op == b"Do"
    )
    pixel_aspect = (float(width) / raster.width) / (float(height) / raster.height)

    for label, columns, extreme in [
        ("left", range(350), min), ("right", range(650, 1000), max),
    ]:
        # The rows lie in the gray central band, clear of the zigzag boundaries.
        rows = range(160, 290)
        boundary = [extreme(x for x in columns if raster.getpixel((x, y))[0] < 190)
                    for y in rows]
        slope, _ = linear_regression(rows, boundary)
        displacement = abs(slope) * pixel_aspect * 1.5 - 1
        print(label, f"{displacement:.6f}")
        assert abs(displacement - Fraction(17, 168)) < 0.002
        assert abs(displacement - Fraction(67, 168)) > 0.29


if __name__ == "__main__":
    main(sys.argv[1])
