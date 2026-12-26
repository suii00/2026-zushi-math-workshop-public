"""Generate the vector graph on the first page of oscillation.tex."""
from math import log, log2, sqrt
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

phi = (1+sqrt(5))/2
threshold = log(1.5)/log(phi)


def height(t):
    p = min(.5, phi**t-1)
    return (-p*log2(p)-(1-p)*log2(1-p) if p else 0)-t


def peak():
    a, b = .001, threshold
    for _ in range(55):
        c = (a+b)/2
        p = phi**c-1
        slope = log(phi)*(p+1)*log2((1-p)/p)-1
        if slope > 0:
            a = c
        else:
            b = c
    return a


def make():
    c = canvas.Canvas("phase.pdf", pagesize=(444, 143), invariant=1)
    c.setTitle("The periodic correction to the exponential rate")
    c.setAuthor("Zushi workshop research notes")
    ink, muted, grid = "#19354B", "#536777", "#D7DFE4"
    blue, red = "#026C6C", "#AD4228"

    def label(x, y, value, size=9, color=muted, align=0, bold=False):
        c.setFont("Helvetica-Bold" if bold else "Helvetica", size)
        c.setFillColor(HexColor(color))
        (c.drawCentredString if not align else
         c.drawString if align > 0 else c.drawRightString)(x, y, value)

    def line(x, y, end, top, color=grid, width=.5):
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(width)
        c.line(x, y, end, top)

    def X(t):
        return 31+394*t

    def Y(y):
        return 21+267*y

    for k in range(5):
        y = Y(k/10)
        line(X(0), y, X(1), y, muted if not k else grid)
        label(24, y-3, str(k/10), align=-1)
    for j in range(6):
        x = X(j/5)
        line(x, 18, x, 21, muted)
        label(x, 6, str(j/5))
    label(7, 134, "f(t)", 9, ink, 1, True)
    label(439, 6, "t", 9, ink, 0, True)
    c.setLineCap(1)
    for u, v, color in [(0, threshold, blue), (threshold, 1, red)]:
        path = c.beginPath()
        path.moveTo(X(u), Y(height(u)))
        for k in range(1, 901):
            t = u+(v-u)*k/900
            path.lineTo(X(t), Y(height(t)))
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(1.9)
        c.drawPath(path)
    best = peak()
    for t, color in [(best, blue), (threshold, red)]:
        c.setFillColor(HexColor(color))
        c.circle(X(t), Y(height(t)), 2.6, fill=1, stroke=0)
    label(X(best), 123, "maximum  %.5f" % height(best), 9, blue, 0, True)
    line(X(threshold)+3, Y(height(threshold))+4, X(threshold)+12, 81, red, .75)
    label(421, 86, "linear tail", 9, red, -1, True)
    label(170, 48, "entropy constraint active", 9, blue, 0)
    c.showPage()
    c.save()
    print("peak, value, threshold", best, height(best), threshold)
    assert abs(height(0)) < 1e-12 and abs(height(1)) < 1e-12
    assert all(-1e-12 <= height(j/10000) <= height(best)+1e-12 for j in range(10001))


if __name__ == "__main__":
    make()
