"""Vector figures for span.tex. Uses ReportLab in the research directory."""
from draw_figures import INK, TEAL, OCHRE, BORDER, GRAY, dot, label
from draw_klein import path, new
from draw_group import PALE, TINT, caption
from draw_detour import arrow


def layers():
    c = new("span-levels", 197, "A string of three crossing slots")
    xs = [55, 192, 329, 466]
    for i, x in enumerate(xs):
        c.setFillColor(PALE)
        c.roundRect(x-40, 23, 80, 139, 9, stroke=0, fill=1)
        caption(c, x, 175, "Level "+str(3-i), 13, INK)
        for y in (52, 92, 132):
            if 0 < i < 3:
                arrow(c,(x-22,y), (x+22,y),TEAL,2.1,.65)
                dot(c,x-22,y,TEAL)
                dot(c,x+22,y,TEAL)
            elif i == 0:
                path(c, [(x-21,92),(x+22,y)], GRAY, 1.8)
            else:
                path(c, [(x-22,y),(x+21,92)], GRAY,1.8)
        if i == 0:
            dot(c,x-21,92,INK,4)
            for y in (52,92,132):
                dot(c,x+22,y,INK)
        if i == 3:
            dot(c,x+21,92,INK,4)
            for y in (52,92,132):
                dot(c,x-22,y,INK)
    for j in range(3):
        a,b=xs[j]+22,xs[j+1]-22
        for y in (52,92,132):
            arrow(c,(a+5,y),(b-5,y),OCHRE,1.8,.62)
        caption(c,(a+b)/2,149,"Slot "+str(j+1),12,OCHRE)
    caption(c,260,5,"Three disjoint interiors, with free first tails and last heads",12,INK)
    c.showPage()
    c.save()


def coupling():
    c=new("span-recombine", 183, "Linkages through a directed chain")
    xs=[37+i*74 for i in range(7)]
    for h,(y,a,b,txt) in enumerate([(134,3,3,"Same index"),(45,4,2,"Different indices")]):
        for i in range(6):
            color=(TEAL if i<b else OCHRE) if not h or i<b or i>=a else GRAY
            arrow(c,(xs[i],y),(xs[i+1],y),color,2.2,.67)
        for i,x in enumerate(xs):
            if i in (a,b):
                c.setFillColor(TINT)
                c.circle(x,y,11,stroke=0,fill=1)
            dot(c,x,y,INK if i in (0,6) else GRAY,4.1)
            if i==0 or i==6:
                caption(c,x,y-21,"fixed in" if not i else "fixed out",11,INK)
        caption(c,xs[0]+20,y+29,txt,12,INK)
        if not h:
            caption(c,xs[3],y+24,"Both need this vertex",12,OCHRE)
            caption(c,xs[3],y-27,"No disjoint linkage",11,OCHRE)
        else:
            caption(c,xs[2],y+18,"extra out",12,TEAL)
            caption(c,xs[4],y+18,"extra in",12,OCHRE)
            caption(c,xs[3],y-31,"Two disjoint paths",11,TEAL)
    path(c,[(12,96),(508,96)],BORDER,.8)
    c.showPage()
    c.save()


if __name__ == "__main__":
    layers()
    coupling()
