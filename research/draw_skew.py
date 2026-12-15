"""Vector diagrams for skew.tex. Run with ReportLab."""
from draw_detour import arrow
from draw_figures import BORDER, GRAY, INK, OCHRE, TEAL, dot, label
from draw_group import caption
from draw_klein import new, path


def corner():
    c = new("skew-corner", 184, "Two first points and a completing row")
    for j in range(2):
        ox = 65+255*j
        for a in range(3):
            for b in range(3):
                dot(c, ox+58*a, 46+53*b, GRAY, 2)
        for a in range(3):
            caption(c, ox+58*a, 27, str(a), 11)
            caption(c, ox-21, 42+53*a, str(a), 11)
        if j:
            path(c, [(ox, 46), (ox, 152)], TEAL, 2.6, 0)
            path(c, [(ox, 46), (ox+116, 46)], OCHRE, 2.6, 0)
        for a, b in ((0, 0), (0, 2), (j+1, 0), (j+1, 2)):
            dot(c, ox+58*a, 46+53*b, OCHRE if j and a and not b else TEAL, 6)
        label(c, ox-21, 166, "p", 14)
        label(c, ox+143, 41, "x", 14)
        caption(c, ox+59, 4, ("No skew corner", "Two completing pairs")[j], 12)
    path(c, [(251, 20), (251, 171)], BORDER, 1)
    c.showPage()
    c.save()


def chains():
    c = new("skew-chain", 178, "Sharing two chains at a hub")
    for i in range(3):
        x = 40+53*i
        arrow(c, (x, 151), (x, 95), TEAL, 1.8)
        label(c, x, 161, f"S{2-i}", 13)
        if i < 2:
            arrow(c, (x, 95), (x+53, 95), OCHRE, 2.5)
        label(c, x, 72, f"A{2-i}", 13)
    arrow(c, (146, 95), (231, 95), TEAL, 2)
    label(c, 190, 108, "0", 13)
    label(c, 231, 109, "c", 16)
    row = [231, 280, 329, 378, 427, 476]
    for j, (x, y) in enumerate(zip(row, row[1:])):
        arrow(c, (x, 95), (y, 95), OCHRE, 2.5)
        label(c, y, 71, f"B{j+1}", 13)
        if j >= 2:
            arrow(c, (y, 95), (y, 151), TEAL, 1.8)
            label(c, y, 161, f"T{4-j}", 13)
    for x in [40, 93, 146]+row:
        dot(c, x, 95, INK, 4.5)
    c.setStrokeColor(OCHRE)
    c.setLineWidth(2.4)
    c.circle(231, 61, 34, stroke=1, fill=0)
    arrow(c, (264.6, 66), (264.6, 56), OCHRE, 2)
    dot(c, 231, 95, INK, 4.5)
    caption(c, 231, 58, "7 red", 12, OCHRE)
    caption(c, 110, 12, "Input cost p", 12, INK)
    caption(c, 405, 12, "Output cost 5 - p", 12, INK)
    c.showPage()
    c.save()


if __name__ == "__main__":
    corner()
    chains()
