"""Vector figures for cut-covers.tex. Run with ReportLab."""
from math import cos, sin, pi
from draw_figures import INK, TEAL, OCHRE, GRAY, BORDER, white, label
from draw_group import PALE, TINT, caption
from draw_klein import new, path
from draw_detour import arrow


def node(c, pt, name, color=GRAY, r=9):
    x, y = pt
    c.setStrokeColor(color)
    c.setLineWidth(1.1)
    c.setFillColor(white if color == GRAY else color)
    c.circle(x,y,r,stroke=1,fill=1)
    label(c,x,y-3.7,name,10.5,INK if color == GRAY else white,"Helvetica-Bold")


def divider(c, h):
    path(c, [(260,8),(260,h-8)], BORDER, 1)


def cuts():
    c = new("cc-cuts", 173, "Two sources form a common cut")
    pts = [(41,113), (41,78), (41,43), (196,113), (196,78), (196,43)]
    divider(c,173)
    for s in (0,1):
        for t in (3,4,5):
            arrow(c, pts[s], pts[t], GRAY, 1.4, .76)
    for i, pos in enumerate(pts):
        node(c, pos, str(i), TEAL if i<2 else GRAY if i==2 else OCHRE)
    caption(c,41,144,"Sources",12)
    caption(c,196,144,"Terminals",12)
    caption(c,121,9,"Source 2 has no outgoing arc.",11)
    for x,txt in [(301,"Vertex"),(380,"First cut"),(468,"Larger cut")]:
        caption(c,x,144,txt,12)
    for t in (3,4,5):
        y=113-35*(t-3)
        node(c,(301,y),str(t),OCHRE)
        caption(c,380,y-4,"{"+str(t)+"}",13,OCHRE)
        c.setFillColor(PALE)
        c.roundRect(434,y-11,68,22,4,stroke=0,fill=1)
        caption(c,468,y-4,"{0, 1}",13,TEAL)
    caption(c,390,9,"The smallest union has size two.",11,TEAL)
    c.showPage()
    c.save()


def layer():
    c = new("cc-pass", 159, "Passing a class of possible upper endpoints to a lower layer")
    divider(c,159)
    caption(c,124,136,"Two possible upper rows",13)
    caption(c,390,136,"One mandatory dummy",13)
    left = [(44,100),(44,49)]
    right = [(198,103),(198,75),(198,47)]
    c.setFillColor(PALE)
    c.roundRect(20,27,48,95,10,stroke=0,fill=1)
    for t, edge in enumerate(((0,0),(0,1),(1,1),(1,2))):
        i,j=edge
        path(c,[left[i],right[j]],OCHRE if t!=1 else BORDER,1.9)
    for p,name in zip(left,("a","b")):
        node(c,p,name,TEAL)
    for p,name in zip(right,("x","y","z")):
        node(c,p,name)
    right2=[(456,y) for _,y in right]
    for p in right2:
        path(c,[(308,75),p],OCHRE,1.9)
    for p,name in zip(right2,("x","y","z")):
        node(c,p,name)
    node(c,(308,75),"d",INK)
    for x,y,s in ((387,98,"a"),(387,80,"b"),(387,49,"b")):
        caption(c,x,y,s,11,TEAL)
    caption(c,124,7,"All edges have the same type.",11,INK)
    caption(c,389,7,"Each choice remembers an upper row.",11,INK)
    c.showPage()
    c.save()


def replace():
    c = new("cc-change", 207, "An extra port repairs an assignment")
    divider(c,207)
    for j in range(2):
        x0=j*260
        caption(c,130+x0,186,["The proposed triple", "One valid replacement"][j],13)
        # Clockwise, with points 0,1,2 visible to both 5 and 6.
        pts=[(x0+164+58*cos((i+1.5)*2*pi/5),
              102+58*sin((i+1.5)*2*pi/5)) for i in range(5)]
        pts.extend([(x0+31,142),(x0+31,100),(x0+31,57)])
        good = {(1,5),(2,6),(3,7)} if j else set()
        for u,v in [(a,b) for a in (0,1,2) for b in (5,6)]+[(3,7)]:
            path(c, [pts[u],pts[v]], BORDER, 1.05)
        for u in range(5):
            v=(u+1)%5
            use=(u==3+j)
            path(c, [pts[u],pts[v]], TEAL if use else GRAY, 2.9 if use else 1.6)
        for u,v in good:
            path(c,[pts[u],pts[v]],OCHRE,2.7)
        for i,p in enumerate(pts):
            node(c,p,str(i),INK if i>=5 else OCHRE if j<=i<j+3 else TEAL)
        caption(c,x0+130,12,["7 has no neighbor in {0, 1, 2}.",
                               "7 takes 3. Match 0 to 4 inside."][j],11,INK)
    c.showPage()
    c.save()


def spectra():
    c = new("cc-comparison", 135, "Two distinct integral matching totals versus the assignment extremes")
    for row, (y,title,marks) in enumerate(((98,"Perfect matching",((2,"2"),(4,"4"))),
                                           (42,"Double cover",((0,"0"),(12,"12"))))):
        caption(c,70,y-4,title,12)
        path(c,[(160,y),(487,y)],BORDER,1.5)
        for i in range(13):
            x=160+i*(327/12)
            path(c,[(x,y-3),(x,y+3)],GRAY,1)
        for i,txt in marks:
            x=160+i*(327/12)
            node(c,(x,y),txt,TEAL if row==0 else OCHRE,11)
    caption(c,260,4,"Four triangles and six outside vertices. Only the extrema are marked.",11,INK)
    c.showPage()
    c.save()


if __name__ == "__main__":
    cuts()
    layer()
    replace()
    spectra()
