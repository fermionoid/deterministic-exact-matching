"""Vector diagrams for the two examples in gammoid.tex."""
from draw_figures import INK, TEAL, OCHRE, GRAY, BORDER, white, label
from draw_group import PALE, TINT, caption
from draw_klein import new
from draw_detour import arrow


def circle(c, x, y, v, color):
    c.setStrokeColor(color)
    c.setFillColor(white if color == GRAY else color)
    c.setLineWidth(1.2)
    c.circle(x, y, 10, fill=1, stroke=1)
    label(c, x, y-3.6, str(v), 11, INK if color == GRAY else white, "Helvetica-Bold")


def growing():
    c = new("gm-growth", 188, "The first cut and the cut after adding predecessors")
    for j in range(2):
        left = 260*j
        caption(c, left+130, 170, ["First boundary", "After adding predecessors"][j],
                13, INK)
        src = [(left+46, 140-i*30) for i in range(4)]
        end = [(left+202, 123-i*58) for i in range(2)]
        for u in src[:3]:
            for v in end:
                arrow(c, u, v, BORDER, 1.6, .74)
        for i, pt in enumerate(src):
            circle(c, *pt, i, (OCHRE if i < 2 else TEAL) if j and i != 3 else GRAY)
        for i, pt in enumerate(end):
            circle(c, *pt, i+4, GRAY if j else TEAL)
        caption(c, left+130, 17,
                ["Rank 2. The cut is {4, 5}.", "Rank 3. Deleting {0, 1} blocks the pair."][j],
                11, TEAL if not j else OCHRE)
    c.setStrokeColor(BORDER)
    c.line(260, 6, 260, 182)
    c.showPage()
    c.save()


def lost():
    c = new("gm-lost", 163, "A query vertex leaves the boundary")
    for j in range(3):
        m = 173*j
        caption(c, m+86, 142,
                ["The query", "A failed pair", "A passing pair"][j], 13, INK)
        pts = [(m+37, 112), (m+37, 73), (m+37, 34), (m+130, 92)]
        for i in range(2):
            arrow(c, pts[i], pts[3], GRAY, 1.8, .57)
        pair = [(), (1, 0), (2, 0)][j]
        for i, pt in enumerate(pts):
            color = OCHRE if i==3 else (TEAL if i in pair else GRAY)
            circle(c, *pt, i, color)
        caption(c, m+86, 6,
                ["{3} has rank 1", "{3, 1, 0} has rank 2", "{3, 2, 0} has rank 3"][j],
                11, INK)
        if j:
            c.setStrokeColor(BORDER)
            c.line(m, 6, m, 153)
    c.showPage()
    c.save()


def assignment():
    c = new("gm-shift", 157, "Moving a free component along an alternating path")
    for j in range(2):
        m = 260*j
        caption(c, m+130, 139,
                ["Initial assignment", "Reassigned along the path"][j], 13, INK)
        comp = [(m+52+i*78, 44) for i in range(3)]
        hubs = [(m+91+i*78, 104) for i in range(2)]
        for i, u in enumerate(hubs):
            for k in (0, 1):
                c.setStrokeColor(TEAL if j != k else BORDER)
                c.setLineWidth(3 if j != k else 1.4)
                c.line(*u, *comp[i+k])
            circle(c,*u,"xy"[i],INK)
        for i, pt in enumerate(comp):
            circle(c, *pt, i, OCHRE if i==2*j else TEAL)
        caption(c, m+130, 10, "Component "+str(2*j)+" is free", 12, OCHRE)
    c.setStrokeColor(BORDER)
    c.line(260, 6, 260, 148)
    c.showPage()
    c.save()


if __name__ == "__main__":
    growing()
    lost()
    assignment()
