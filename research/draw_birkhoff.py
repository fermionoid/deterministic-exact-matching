"""Vector figures for birkhoff.tex. Run in this directory with ReportLab."""
from birkhoff import cancel_board, remove
from draw_figures import INK, TEAL, OCHRE, GRAY, BORDER, HexColor, label, white
from draw_group import caption, PALE, TINT
from draw_klein import new, path

BLUE = HexColor("#235482")
SKY = HexColor("#EAF2FA")


def ribbons():
    lam = (9, 6, 5, 3, 3, 2, 1)
    c = new("ribbons", 178, "Three removable ribbons of length five")
    for x, row, title, change, color, fill in (
        (88, 0, "Arm", "8 to 3", TEAL, PALE),
        (260, 2, "Arm and leg", "2 to -3", OCHRE, TINT),
        (432, 4, "Leg", "-2 to -7", TEAL, PALE)
    ):
        _, tau = remove(lam, 5, row)
        label(c, x, 159, title, 13, INK, "Helvetica-Bold")
        for i, width in enumerate(lam):
            for j in range(width):
                mark = i >= len(tau) or j >= tau[i]
                left, top = x-4.5*16+j*16, 146-16*i
                c.setFillColor(fill if mark else white)
                c.setStrokeColor(color if mark else GRAY)
                c.setLineWidth(.75)
                c.rect(left, top-16, 16, 16, stroke=1, fill=1)
                if mark:
                    c.setFillColor(color)
                    c.circle(left+8, top-8, 2.5, stroke=0, fill=1)
                if i == j:
                    path(c, [(left+3, top-3), (left+13, top-13)], INK, .9)
        caption(c, x, 9, f"Row {row+1}     {change}", 12, color)
    c.showPage()
    c.save()


def pair():
    c = new("birkhoff-pair", 171, "Two opposite terms of the same weight")
    p, q = (0, 2, 4, 1, 3), (1, 0, 4, 3, 2)
    board = cancel_board(p, q, 6, 1, full=True)
    for x, perm, name in [(82, p+(5,), "Odd"), (438, q+(5,), "Even")]:
        for i, row in enumerate(board):
            for j, e in enumerate(row):
                left, top = x-66+j*22, 142-i*22
                color, pale = (BLUE, SKY) if e == "B" else (OCHRE, TINT)
                c.setFillColor(color if j == perm[i] else pale)
                c.roundRect(left+1, top-21, 20, 20, 2, stroke=0, fill=1)
                label(c, left+11, top-15, e, 10, white if j == perm[i] else color,
                      "Helvetica-Bold" if j == perm[i] else "Helvetica")
        label(c, x, 151, name, 13, INK, "Helvetica-Bold")
    for y, t in [(127, "Target"), (77, "Blue exponents"), (27, "Red exponent pair")]:
        caption(c, 260, y, t, 11, INK)
    for y, t, color in [(105, "1 red edge", OCHRE), (55, "(25, 75)", BLUE),
                        (5, "(25, 125)", OCHRE)]:
        label(c, 260, y, t, 16, color, "Helvetica-Bold")
    c.showPage()
    c.save()


if __name__ == "__main__":
    ribbons()
    pair()
