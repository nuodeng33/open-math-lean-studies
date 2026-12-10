"""Draw the certified equal-importance slice in Section 6.3 of MAIS-O51."""

from pathlib import Path

import reportlab
from reportlab.lib.colors import HexColor, white
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas


def draw_slice(path: Path) -> None:
    fonts = Path(reportlab.__file__).with_name("fonts")
    pdfmetrics.registerFont(TTFont("PhaseSans", str(fonts / "Vera.ttf")))
    pdfmetrics.registerFont(TTFont("PhaseSansBold", str(fonts / "VeraBd.ttf")))
    page = canvas.Canvas(str(path), pagesize=(452, 245), invariant=1, initialFontName="PhaseSans")
    page.setTitle("Certified equal-importance phase bounds for MAIS-O51")
    left, right, bottom, top = 61, 418, 44, 223
    lower_s, upper_s, upper_penalty = 2 / 3, 1, 1.24

    def x(sparsity):
        return left + (sparsity - lower_s) / (upper_s - lower_s) * (right - left)

    def y(normalized_penalty):
        return bottom + normalized_penalty / upper_penalty * (top - bottom)

    def polygon(vertices):
        outline = page.beginPath()
        outline.moveTo(*vertices[0])
        for vertex in vertices[1:]:
            outline.lineTo(*vertex)
        outline.close()
        return outline

    ink = HexColor("#243246")
    pure = HexColor("#e9f0f8")
    mixed = HexColor("#e0f2ec")
    bracket = HexColor("#fbf3dc")
    hatch = HexColor("#e4d4a9")
    mid = (left + right) / 2

    page.setFillColor(pure)
    page.rect(left, y(1), right - left, top - y(1), fill=1, stroke=0)
    page.setFillColor(mixed)
    page.drawPath(
        polygon([(left, bottom), (right, bottom), (right, y(1 / 2)), (left, y(1 / 3))]),
        fill=1, stroke=0,
    )
    band = polygon([(left, y(1 / 3)), (right, y(1 / 2)), (right, y(1)), (left, y(1))])
    page.saveState()
    page.setFillColor(bracket)
    page.drawPath(band, fill=1, stroke=0)
    page.clipPath(band, stroke=0, fill=0)
    page.setStrokeColor(hatch)
    page.setLineWidth(0.45)
    for start in range(left - (top - bottom), right, 9):
        page.line(start, bottom, start + (top - bottom), top)
    page.restoreState()

    page.setStrokeColor(ink)
    page.setLineWidth(0.85)
    page.line(left, y(1), right, y(1))
    page.line(left, y(1 / 3), right, y(1 / 2))
    page.lines([(left, bottom, right, bottom), (left, bottom, left, top)])
    page.setDash(2.5, 2.5)
    page.line(right, bottom, right, top)
    page.setDash()

    page.setFillColor(ink)
    page.setFont("PhaseSans", 9)
    for sparsity, label in [(2 / 3, "2/3"), (3 / 4, "3/4"), (7 / 8, "7/8"), (1, "1 (excluded)")]:
        page.line(x(sparsity), bottom, x(sparsity), bottom - 4)
        page.drawCentredString(x(sparsity), bottom - 16, label)
    for penalty, label in [(0, "0"), (1 / 2, "1/2"), (1, "1")]:
        page.line(left - 4, y(penalty), left, y(penalty))
        page.drawRightString(left - 8, y(penalty) - 3, label)
    page.setFont("PhaseSans", 10)
    page.drawCentredString(mid, 10, "Sparsity  S")
    page.saveState()
    page.translate(17, (top + bottom) / 2)
    page.rotate(90)
    page.drawCentredString(0, 0, "Normalized penalty")
    page.restoreState()

    page.setFont("PhaseSansBold", 12)
    page.drawCentredString(mid, y(1.10), "Certified pure storage")
    page.drawCentredString(mid, y(0.13), "Certified mixed storage")
    page.setFillColor(white)
    label_width = pdfmetrics.stringWidth("First-order transition bracket", "PhaseSansBold", 12) + 26
    page.roundRect(mid - label_width / 2, y(0.65) - 8, label_width, 34, 4, fill=1, stroke=0)
    page.setFillColor(ink)
    page.drawCentredString(mid, y(0.65) + 11, "First-order transition bracket")
    page.setFont("PhaseSans", 9)
    page.drawCentredString(mid, y(0.65) - 1, "Exact location given by the root rule")
    page.drawRightString(right - 6, y(1 / 2) - 14, "lower bound  S/2")
    page.showPage()
    page.save()


if __name__ == "__main__":
    draw_slice(Path(__file__).with_name("certified-phase-slice.pdf"))
