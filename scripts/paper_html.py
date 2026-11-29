"""Finish the HTML version of the paper produced by make4ht.

Usage: paper_html.py MAIN_TEX HTML_FILE

The macros defined with \\newcommand in the preamble of MAIN_TEX are
passed to MathJax, which would otherwise not know them; the page gets
the web stylesheet and a navigation bar; and the file is renamed
index.html, so that the paper is served at <site>/paper/.
"""

import json
import re
import sys
from pathlib import Path


def braced(s, i):
    """Return the contents of the brace group starting at s[i] and the
    index just past it."""
    assert s[i] == "{"
    depth = 0
    for j in range(i, len(s)):
        if s[j] == "{":
            depth += 1
        elif s[j] == "}":
            depth -= 1
            if depth == 0:
                return s[i + 1 : j], j + 1
    raise ValueError("unbalanced braces")


def macros(tex):
    preamble = tex.split("\\begin{document}", 1)[0]
    out = {}
    for m in re.finditer(r"\\newcommand\{\\(\w+)\}", preamble):
        i = m.end()
        nargs = 0
        a = re.match(r"\[(\d)\]", preamble[i:])
        if a:
            nargs = int(a.group(1))
            i += a.end()
        body, _ = braced(preamble, i)
        # MathJax reads @ followed by = or a relation as an arrow of
        # amscd, so @ is braced.
        body = body.replace("@", "{@}")
        out[m.group(1)] = [body, nargs] if nargs else body
    return out


NAV = """<nav class="web-nav">
  <a href="../">Documentation</a>
  <a href="paper.pdf">PDF</a>
  <a href="https://github.com/HanielUlises/Possible-World-Semantics">Repository</a>
</nav>
"""


def main():
    tex = Path(sys.argv[1]).read_text()
    html_path = Path(sys.argv[2])
    html = html_path.read_text()

    config = {
        "loader": {"load": ["[tex]/mathtools"]},
        "tex": {
            "tags": "ams",
            "packages": {"[+]": ["mathtools"]},
            "macros": macros(tex),
        },
    }
    script = "<script>window.MathJax = " + json.dumps(config) + ";</script>"
    html, n = re.subn(r"<script>window\.MathJax = .*?</script>", lambda _: script, html, flags=re.S)
    if n != 1:
        sys.exit("MathJax configuration not found")

    head = (
        "<link href='web.css' rel='stylesheet' type='text/css' />\n"
        "<link rel='preconnect' href='https://fonts.googleapis.com' />\n"
        "<link href='https://fonts.googleapis.com/css2?family=EB+Garamond:ital,wght@0,400;0,500;0,600;1,400;1,500&amp;family=JetBrains+Mono:wght@400&amp;display=swap' rel='stylesheet' />\n"
        "</head>"
    )
    html = html.replace("</head>", head, 1)
    html = re.sub(r"<body>", "<body>\n" + NAV + "<main class='web-page'>", html, count=1)
    html = html.replace("</body>", "</main>\n</body>", 1)

    html_path.with_name("index.html").write_text(html)
    html_path.unlink()


if __name__ == "__main__":
    main()
