"""Vector figures for holes.tex. Run here with ReportLab."""
from math import cos, sin, pi
from draw_figures import GRAY, INK, OCHRE, TEAL, dot, label
from draw_group import PALE, TINT, caption
from draw_klein import new, path
from draw_detour import arrow


def holes():
    c = new("holes-example", 200, "Two holes unlock two formerly unusable chords")
    for j, cx in enumerate((84, 260, 436)):
        center = cx, 109
        def pt(i, r):
            a = pi/2-i*pi/4
            return center[0]+r*cos(a), center[1]+r*sin(a)
        occ = [set(), {1, 5}, {1, 5}][j]
        mark = [[], [(0, 4), (2, 3), (6, 7)], [(0, 2), (3, 4), (6, 7)]][j]
        for u in range(8):
            v = (u+1) % 8
            if u not in occ and v not in occ:
                path(c, [pt(u, 56), pt(v, 56)], GRAY, 1.4)
        for e in ((0, 2), (0, 4)):
            path(c, [pt(v, 56) for v in e], OCHRE, 1.4)
        for e in mark:
            path(c, [pt(v, 56) for v in e], TEAL, 3.4)
        for i in range(8):
            x, y = pt(i, 56)
            if i in occ:
                for d in (1, -1):
                    path(c, [(x-4, y-d*4), (x+4, y+d*4)], OCHRE, 2)
            else:
                dot(c, x, y, INK, 4)
            x, y = pt(i, 69)
            label(c, x, y-4, str(i), 13, INK if i not in occ else OCHRE, "Times-Roman")
        label(c, cx-11, 103, "4", 15, OCHRE)
        label(c, cx+22, 121, "7", 15, OCHRE)
        caption(c, cx, 12, ("Original graph", "Matching of weight 4", "Matching of weight 7")[j],
                13, TEAL if j else INK)
    c.showPage()
    c.save()


def assignment():
    c = new("holes-entry", 176, "A tight case with two external entrances to one column")
    c.setFillColor(PALE)
    c.roundRect(335, 29, 169, 137, 14, fill=1, stroke=0)
    c.setFillColor(TINT)
    c.roundRect(12, 29, 117, 137, 14, fill=1, stroke=0)
    pts = [(40, 61), (40, 126), (189, 61), (189, 126), (365, 94), (471, 62), (471, 126)]
    for a, b in [(0, 2), (1, 3), (2, 4), (3, 4), (4, 5), (5, 6), (6, 4)]:
        arrow(c, pts[a], pts[b], TEAL if a >= 4 else OCHRE, 2.2)
    for i, (x, y) in enumerate(pts):
        dot(c, x, y, TEAL if i >= 4 else OCHRE, 5)
    label(c, 369, 114, "i", 16, TEAL)
    label(c, 412, 142, "L", 17, TEAL)
    for y in [73, 138]:
        caption(c, 70, y, "deviation 1", 11, OCHRE)
    caption(c, 70, 9, "Empty columns", 12, OCHRE)
    caption(c, 230, 9, "External paths", 12, OCHRE)
    caption(c, 418, 9, "Refill this component", 12, TEAL)
    c.showPage()
    c.save()


if __name__ == "__main__":
    holes()
    assignment()
