"""Figures for fixed-group.tex. Run with ReportLab from this directory."""
from draw_figures import INK, TEAL, OCHRE, GRAY, BORDER, HexColor, label, dot
from draw_klein import new, path
from draw_detour import arrow

PALE = HexColor("#E6F4F1")
TINT = HexColor("#F8EBE3")


def caption(c, x, y, s, size=11, color=INK):
    label(c, x, y, s, size, color, "Helvetica")


def transfer():
    c = new("terminals", 152, "Mark one occurrence of an arc in a walk")
    for x, name in [(36, "S"), (484, "T")]:
        c.setFillColor(PALE)
        c.roundRect(x-18, 9, 36, 116, 10, stroke=0, fill=1)
        label(c, x, 133, name, 15)
    y = 67
    for i, z in enumerate((27, 67, 107)):
        arrow(c, (36, z), (211, y), TEAL, 1.7)
        arrow(c, (309, y), (484, z), TEAL, 1.7)
        dot(c, 36, z, TEAL, 4)
        dot(c, 484, z, TEAL, 4)
    arrow(c, (211, y), (309, y), OCHRE, 2.5)
    for x, t in ((211, "u"), (309, "v")):
        dot(c, x, y, INK, 4)
        label(c, x, y-18, t, 16)
    label(c, 260, y+11, "e", 16, OCHRE)
    caption(c, 129, 118, "prefix column", 12, TEAL)
    caption(c, 391, 118, "suffix row", 12, TEAL)
    caption(c, 260, 11, "A marked walk splits into two independent pieces.", 11)
    c.showPage()
    c.save()


def reserve():
    c = new("reserved-wall", 258, "Protected rows and columns of the wall")
    # Each intersection depicts a shared directed segment, contracted to one dot.
    xx = [38+37*i for i in range(13)]
    yy = [211-17*i for i in range(12)]
    c.setFillColor(PALE)
    c.rect(xx[3]-10, yy[-1]-6, xx[9]-xx[3]+20, yy[0]-yy[-1]+12, stroke=0, fill=1)
    c.rect(xx[0]-10, yy[7]-6, xx[-1]-xx[0]+20, yy[4]-yy[7]+12, stroke=0, fill=1)
    c.setFillColor(TINT)
    c.rect(xx[5]-12, yy[-1]-6, xx[7]-xx[5]+24, yy[0]-yy[-1]+12, stroke=0, fill=1)
    for i, x in enumerate(xx):
        active = 3 <= i <= 9
        color, w = (TEAL, 1.25) if active else (GRAY, .65)
        arrow(c, (x, yy[0]), (x, yy[-1]), color, w, .27)
        if not active:
            path(c, [(x, yy[4]), (x, yy[7])], TEAL, 1.25)
        path(c, [(x, yy[0]), (x, yy[0]+6)], color, w)
    for i, y in enumerate(yy):
        active = 4 <= i <= 7
        start, end = ((xx[0], y), (xx[-1], y)) if i % 2 == 0 else ((xx[-1], y), (xx[0], y))
        arrow(c, start, end, TEAL if active else GRAY, 1.25 if active else .65, .123)
        if not active:
            path(c, [(xx[3], y), (xx[9], y)], TEAL, 1.25)
        for j, x in enumerate(xx):
            if active or 3 <= j <= 9:
                c.setFillColor(TEAL)
                c.circle(x, y, 1.75, stroke=0, fill=1)
    for i, j, t in [(1, 4, "T"), (11, 7, "S"), (3, 2, "T"), (9, 8, "S"),
                    (3, 9, "S"), (9, 1, "T")]:
        x, y = xx[i], yy[j]
        dot(c, x, y, OCHRE, 4.3)
        label(c, x + (11 if i >= 6 else -11), y+4, t, 13, OCHRE)
    caption(c, xx[6], 235, "middle", 12, OCHRE)
    caption(c, (xx[3]+xx[4])/2, 235, "left flank", 12, TEAL)
    caption(c, (xx[8]+xx[9])/2, 235, "right flank", 12, TEAL)
    caption(c, 260, 3, "Columns continue from bottom to top.", 11)
    c.showPage()
    c.save()


def winding():
    c = new("winding", 180, "A cyclic shift using two occupied tracks and one spare")
    xs = [36, 119, 251, 395, 487]
    y = [142, 89, 36]
    for row in y:
        path(c, [(xs[0], row), (xs[-1], row)], BORDER, 1)
    for x in xs[1:-1]:
        path(c, [(x, 162), (x, 16)], BORDER, 1)
    path(c, [(36, 142), (251, 142), (251, 89), (487, 89)], TEAL, 2.8, 1)
    path(c, [(36, 89), (119, 89), (119, 36), (395, 36), (395, 13)], OCHRE, 2.8, 1)
    arrow(c, (395, 36), (395, 13), OCHRE, 2.8, .95)
    path(c, [(395, 165), (395, 142), (487, 142)], OCHRE, 2.8, 1)
    for x, z, t, color in [(36, 142, "A", TEAL), (36, 89, "B", OCHRE),
                            (487, 142, "B", OCHRE), (487, 89, "A", TEAL)]:
        dot(c, x, z, color, 4)
        label(c, x+(-14 if x == 36 else 14), z-5, t, 15, color)
    caption(c, 70, 45, "spare", 12)
    caption(c, 337, 13, "wrap", 11, OCHRE)
    caption(c, 337, 164, "wrap", 11, OCHRE)
    for x, t in [(119, "1"), (251, "2"), (395, "3")]:
        label(c, x+12, 114, t, 13, INK, "Helvetica-Bold")
    c.showPage()
    c.save()


def nails():
    c = new("nail-detail", 141, "Shared segments and the nails of a directed wall")
    # Example of a rightward row crossing and a leftward row crossing.
    for i, x in enumerate((121, 399)):
        sign = 1 if i == 0 else -1
        a, b = (x-18*sign, 84), (x+18*sign, 56)
        arrow(c, (x-106*sign, 84), a, TEAL, 2)
        arrow(c, b, (x+106*sign, 56), TEAL, 2)
        arrow(c, (a[0], 129), a, INK, 1.8)
        arrow(c, b, (b[0], 11), INK, 1.8)
        arrow(c, a, b, OCHRE, 2.6)
        for pt, tag, dy in ((a, "first", 4), (b, "last", -11)):
            dot(c, *pt, INK)
            caption(c, pt[0]+(23*sign if pt == a else -23*sign), pt[1]+dy, tag)
        caption(c, x+76*sign, 68, "row", 11, TEAL)
        caption(c, a[0]-31*sign, 115, "column", 11)
    c.showPage()
    c.save()


if __name__ == "__main__":
    transfer()
    reserve()
    winding()
    nails()
