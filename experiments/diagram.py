"""Create paper/rows.pdf from the binary recursion with ReportLab 4.4."""
from pathlib import Path
import reportlab
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from check import differences, gap

out = Path(__file__).resolve().parents[1] / 'paper' / 'rows.pdf'
fonts = Path(reportlab.__file__).resolve().parent / 'fonts'
for name in ('Vera', 'VeraBd'):
    pdfmetrics.registerFont(TTFont(name, str(fonts / (name + '.ttf'))))
c = canvas.Canvas(str(out), pagesize=(480, 162), invariant=1, initialFontName='Vera')
c.setTitle('Two binary constructions at depth three')
c.setAuthor('Stefan Creadore')
ink, blue, orange, rule = map(HexColor, ('#162C40', '#10677C', '#B55126', '#C4D0D6'))


def label(x, y, s, size=9, font='Vera', color=ink, align='left'):
    c.setFont(font, size)
    c.setFillColor(color)
    put = c.drawCentredString if align == 'center' else c.drawString
    put(x, y, str(s))


def panel(top, title, E):
    xs = [0]
    for _ in range(3):
        w = xs[-1]
        xs += [2*w + E(w) + x for x in xs]
    ds = [d for d in differences(xs, xs) if d >= 0]
    label(2, top, title, 10, 'VeraBd')
    label(302, top, f'Span {xs[-1]}     Largest jump in differences {gap(ds)}', 8.1)
    pos = lambda i: 101 + 20*i
    for row, points, name in ((top-18, xs, 'Selected points'), (top-39, ds, 'Differences')):
        label(2, row-3, name)
        c.setStrokeColor(rule)
        c.setLineWidth(0.65)
        c.line(pos(0), row, pos(xs[-1]), row)
        for x in range(xs[-1]+1):
            if x in points:
                c.setFillColor(blue)
                c.circle(pos(x), row, 3.35, stroke=0, fill=1)
            elif points is ds:
                c.setStrokeColor(orange)
                c.setLineWidth(1.2)
                for dy in (2.4, -2.4):
                    c.line(pos(x)-2.4, row-dy, pos(x)+2.4, row+dy)
            else:
                c.setStrokeColor(rule)
                c.setLineWidth(0.8)
                c.line(pos(x), row-2.6, pos(x), row+2.6)
    for x in range(xs[-1]+1):
        label(pos(x), top-55, x, 8, color=ink if x in ds else orange, align='center')


panel(151, 'A    Unit allowance', lambda s: 1)
c.setStrokeColor(rule)
c.line(2, 82, 474, 82)
panel(65, 'B    Logarithmic allowance', lambda s: (s+1).bit_length())
c.showPage()
c.save()
