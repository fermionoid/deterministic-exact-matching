"""Vector diagrams for the modulo-four draft, using ReportLab."""
from draw_figures import Canvas, GRAY, INK, OCHRE, OUT, TEAL, dot, label, white
from draw_detour import arrow


def swap():
    c = Canvas(str(OUT / "swap.pdf"), pagesize=(530, 142), invariant=1)
    c.setTitle("Two decompositions at a pair of common vertices")
    for shift, original in [(0, True), (275, False)]:
        c.saveState()
        c.translate(shift, 0)
        x, y = (26, 65), (228, 65)
        label(c, 127, 124, "Original cycles" if original else "After switching",
              12, INK, "Helvetica-Bold")
        for index, (mid, forward) in enumerate(((104, True), (29, False),
                                                (78, True), (55, False))):
            ends = (x, y) if forward else (y, x)
            color = TEAL if index in ((0, 1) if original else (0, 3)) else OCHRE
            u, v = ((63, mid), (191, mid)) if forward else ((191, mid), (63, mid))
            c.setLineWidth(2.3)
            c.setStrokeColor(color)
            c.setLineCap(1)
            c.line(*ends[0], *u)
            arrow(c, u, v, color, 2.3, at=.56)
            c.line(*v, *ends[-1])
            label(c, 92, mid+5 if forward else mid-12, ["A", "B", "C", "D"][index], 12, color)
        for k, pt in zip("xy", [x, y]):
            dot(c, *pt, INK, 3.9)
            label(c, pt[0]-12 if k == "x" else pt[0]+12, pt[1]-3, k, 14)
        c.restoreState()
    c.showPage()
    c.save()


def detour():
    c = Canvas(str(OUT / "bypass.pdf"), pagesize=(530, 146), invariant=1)
    c.setTitle("A path avoiding a common vertex and a second forbidden position")
    tracks = {"i": 112, "j": 86, "u": 51, "v": 23}
    for name, y in tracks.items():
        label(c, 11, y-3, name, 14)
        arrow(c, (25, y), (517, y), GRAY, 1.25, at=.94)
    for x, name in [(158, "first"), (349, "last")]:
        label(c, x, 132, name, 10, INK, "Helvetica")
        c.setStrokeColor(INK)
        c.setLineWidth(1.1)
        c.line(x, 86, x, 112)
        for y in (86, 112):
            dot(c, x, y, INK, 2.7)
    c.setStrokeColor(OCHRE)
    c.setLineWidth(2)
    c.line(251, 86, 251, 112)
    for y in (86, 112):
        dot(c, 251, y, OCHRE, 3.1)
    label(c, 263, 96, "g", 13, OCHRE)
    dot(c, 75, 112, OCHRE, 4)
    label(c, 75, 122, "h", 13, OCHRE)
    points = [(25, 86), (112, 86), (112, 51), (221, 51), (221, 23),
              (441, 23), (441, 112), (517, 112)]
    for x in (112, 221, 441):
        c.setStrokeColor(white)
        c.setLineWidth(7)
        ys = [v for u, v in points if u == x]
        c.line(x, min(ys), x, max(ys))
    for p, q in zip(points, points[1:]):
        arrow(c, p, q, TEAL, 2.3, at=.52)
    for x, y in points[1:-1]:
        dot(c, x, y, TEAL, 3.5)
    c.showPage()
    c.save()


def gaps():
    c = Canvas(str(OUT / "gaps.pdf"), pagesize=(530, 138), invariant=1)
    c.setTitle("Correspondence between contact gaps")
    for left, split in [(0, False), (270, True)]:
        c.saveState()
        c.translate(left, 0)
        title = "All differences zero" if not split else "Two differences equal two"
        label(c, 130, 118, title, 11, INK, "Helvetica-Bold")
        for tag, y in zip(("i", "j"), (84, 40)):
            label(c, 10, y-4, tag, 14)
            arrow(c, (23, y), (248, y), GRAY, 1.2, .96)
        for x, tag in ((37, "x"), (135, "y"), (225, "x")):
            c.setStrokeColor(GRAY)
            c.setLineWidth(1.1)
            c.line(x, 40, x, 84)
            dot(c, x, 40, INK, 2.8)
            dot(c, x, 84, INK, 2.8)
            label(c, x, 95, tag, 12)
        for y, reverse in ((84, False), (40, split)):
            for x, symbol, color in [(83, "k", TEAL), (179, "l", OCHRE)]:
                xx = 262-x if reverse else x
                dot(c, xx, y, color, 4)
                label(c, xx, y-17, symbol, 14, color)
        c.restoreState()
    c.showPage()
    c.save()


if __name__ == "__main__":
    swap()
    gaps()
    detour()
