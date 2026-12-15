"""A sampled one-particle Ehrenfest chain conditioned on two OFF readings.

Run python -m pip install Pillow and then python make_motion.py.
The GIF is written next to this file.
"""

from math import cos, cosh, exp, factorial, tau
from functools import lru_cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

SIZE = (840, 420)
S = 2
NAVY, TEXT, DIM = "#0B192B", "#FFF8E8", "#AEC3D9"
MINT, GOLD, CORAL = "#57E1C5", "#FFCA61", "#FF8977"
GRID = "#2A435F"


@lru_cache(None)
def font(size, style):
    windows, dejavu = {
        "body": ("segoeui", "DejaVuSans"),
        "bold": ("segoeuib", "DejaVuSans-Bold"),
        "mono": ("consola", "DejaVuSansMono"),
    }[style]
    for name in (f"C:/Windows/Fonts/{windows}.ttf", f"{dejavu}.ttf"):
        try:
            return ImageFont.truetype(name, S * size)
        except OSError:
            pass
    return ImageFont.load_default(size=S * size)


class Canvas:
    def __init__(self):
        self.image = Image.new("RGB", tuple(S * n for n in SIZE), NAVY)
        self.draw = ImageDraw.Draw(self.image)

    def label(self, x, y, text, size=17, color=TEXT, style="body", anchor="lm"):
        self.draw.text((S*x, S*y), text, color, font(size, style), anchor=anchor)

    def line(self, pts, color=GRID, width=1):
        self.draw.line([(round(S*x), round(S*y)) for x, y in pts],
                       color, round(S * width), joint="curve")

    def dot(self, x, y, r, color):
        self.draw.ellipse(((x-r)*S, (y-r)*S, (x+r)*S, (y+r)*S), color)

    def render(self):
        return self.image.resize(SIZE, Image.Resampling.LANCZOS)


COUNT = 96
# Sample event times as fixed fractions of the displayed observation interval.
# Each row represents just one of the possible paths with its count.
EXAMPLES = [(), (.27, .73), (.12, .37, .65, .86),
            (.08, .20, .33, .47, .68, .90)]
COLORS = (MINT, GOLD, CORAL, "#AFA7F9")


def given_off(t):
    # At unit rate, K is Poisson(t). Ending OFF means K is even.
    even_probability = (1+exp(-2*t))/2
    assert abs(exp(-t)*cosh(t)-even_probability) < 1e-12
    first = [t**k/factorial(k)/cosh(t) for k in (0, 2, 4)]
    rest = 1-sum(first)
    assert 0 < rest < 1
    assert abs(rest-sum(t**k/factorial(k)/cosh(t) for k in range(6, 40, 2))) < 1e-12
    return first+[rest]


def frame(i):
    gap = .7 + 1.4*(1-cos(tau*i/COUNT))
    left, right = 87, 87+103*gap
    c = Canvas()
    c.label(33, 34, "What happened between two OFF readings?", 25, TEXT, "bold")
    c.label(803, 35, f"Gap  {gap:.2f}", 20, GOLD, "mono", "rm")
    c.line([(34, 64), (806, 64)])
    c.label(33, 91, "Possible paths", 18, TEXT, "bold")
    c.label(504, 91, "Flip count", 17, TEXT, "bold")
    c.label(804, 91, "Chance given both readings", 16, DIM, "body", "rm")
    c.line([(481, 81), (481, 373)])
    for col in [left, right]:
        c.line([(col, 111), (col, 368)], "#63788F", 1.5)
    for n, (times, p, color) in enumerate(zip(EXAMPLES, given_off(gap), COLORS)):
        y = 152+70*n
        c.label(64, y-28, "ON", 14, DIM, "mono", "rm")
        c.label(64, y, "OFF", 14, DIM, "mono", "rm")
        for h in (y-28, y):
            c.line([(left, h), (447, h)], GRID)
        points = [(left, y)]
        assert len(times) == 2*n
        for j, fraction in enumerate(times):
            x = left+(right-left)*fraction
            points.extend([(x, points[-1][1]), (x, y-28*((j+1) % 2))])
        points.append((right, y))
        c.line(points, color, 3)
        for col in (left, right):
            c.dot(col, y, 7, NAVY)
            c.dot(col, y, 5, TEXT)
        c.label(505, y-14, ["0", "2", "4", "6+"][n], 23, color, "mono")
        c.line([(555, y-14), (718, y-14)], "#1A3147", 12)
        if p*163 >= .5:
            c.line([(555, y-14), (555+163*p, y-14)], color, 12)
        chance = "<0.1%" if p < .001 else f"{100*p:.1f}%"
        c.label(803, y-14, chance, 19, TEXT, "mono", "rm")
    c.label(420, 396, "The switch flips once per unit of time on average.",
            17, DIM, "body", "mm")
    return c.render()


def save():
    # Keep one palette throughout so the labels do not shimmer between frames.
    palette = frame(COUNT//2).quantize(colors=112)
    frames = [frame(i).quantize(palette=palette, dither=Image.Dither.NONE)
              for i in range(COUNT)]
    frames[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=frames[1:], duration=70, loop=0, disposal=1,
                   optimize=True)


if __name__ == "__main__":
    save()
