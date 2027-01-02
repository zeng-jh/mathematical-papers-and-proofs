"""Build the publication index, paper pages, Scholar metadata and sitemap.

Run python -B build_site.py, or pass --check to compare with the committed site.
Only the files generated here are updated. Verification files stay in docs/.
"""
import argparse
import datetime as dt
from html import escape
import json
from pathlib import Path
import re
from string import Template

ROOT = Path(__file__).resolve().parent
SITE = ROOT / 'docs'
HOME = 'https://zeng-jh.github.io/mathematical-papers-and-proofs/'
GITHUB = 'https://github.com/zeng-jh/mathematical-papers-and-proofs'
SITE_NAME = 'Mathematical Papers and Proofs'
AUTHOR = 'Jinhong Zeng'

# Keep web addresses independent of the title and the dated source folders.
PAPERS = [
    dict(folder='Density-one-for-ordinary-reduction-over-the-connected-monodromy-field-December-31-2026',
         slug='ordinary-reduction', key='Zeng2026OrdinaryReduction',
         summary='Serre’s ordinary reduction conjecture holds over the connected monodromy field, with both natural and Dirichlet density one.',
         status='Main theorem checked in Lean',
         verification='Lean 4.34.1 checks Theorem 1.1 for the field defined at 101, including the exceptional count and both density limits. Independence across auxiliary primes and the septic example in Corollary 1.2 are outside this check.',
         theorem='Serre’s ordinary reduction conjecture', pages=24,
         result="""Let <i>A</i> be an abelian variety of positive dimension over a number field <i>K</i>. Let <i>F</i> be the field fixed by the preimage of the identity component of its 101-adic algebraic monodromy group. Count all finite places of <i>F</i> of norm at most <i>x</i> where <i>A</i> fails to have good ordinary reduction. Their number satisfies""",
         formula="""<math display="block" aria-label="B sub A F of x is little o of x over log x as x tends to infinity"><mrow>
<msub><mi>B</mi><mrow><mi>A</mi><mo>,</mo><mi>F</mi></mrow></msub><mo>(</mo><mi>x</mi><mo>)</mo><mo>=</mo>
<mi>o</mi><mo>(</mo><mfrac><mi>x</mi><mrow><mi>log</mi><mi>x</mi></mrow></mfrac><mo>)</mo>
<mspace width="1em"/><mi>x</mi><mo>→</mo><mo>∞</mo></mrow></math>""",
         note='The same finite extension works for every cutoff. Over this field the good ordinary places have natural and Dirichlet density one.',
         links=[('Lean proof and replay','tree','formal'),('Finite calculations','tree','certificates')]),
    dict(folder='The-sharp-effective-Bogomolov-conjecture-for-transverse-subvarieties-of-abelian-varieties-December-30-2026',
         slug='sharp-effective-bogomolov', key='Zeng2026Bogomolov',
         summary='A proposed lower bound for the essential minimum with the optimal degree exponent and no logarithmic loss.',
         status='Coordinate bounds checked in Lean',
         verification='Lean checks the coordinate formulations of Theorem 1.1 and Corollaries 1.2, 7.1 and 7.2. The geometric interpretation and the proof of optimality in Proposition 1.3 remain outside Lean.',
         theorem='Proposed theorem', pages=11,
         result="""Let <i>A</i> be an abelian variety of dimension <i>g</i> over a number field, with a symmetric ample line bundle <i>L</i>. Let <i>V</i> be a transverse integral subvariety over the algebraic closure, of dimension <i>n</i> and codimension <i>r</i> = <i>g</i> − <i>n</i>, both positive. Transversality means that no translate of a proper abelian subvariety contains <i>V</i>.""",
         formula="""<math display="block" aria-label="The essential minimum of V is at least c sub g n times the ratio of the degrees of A and V raised to the power one over r."><mrow>
<msub><mi>μ</mi><mi>L</mi></msub><mo stretchy="false">(</mo><mi>V</mi><mo stretchy="false">)</mo><mo>≥</mo>
<msub><mi>c</mi><mrow><mi>g</mi><mo>,</mo><mi>n</mi></mrow></msub>
<msup><mrow><mo>(</mo><mfrac><mrow><msub><mi>deg</mi><mi>L</mi></msub><mi>A</mi></mrow><mrow><msub><mi>deg</mi><mi>L</mi></msub><mi>V</mi></mrow></mfrac><mo>)</mo></mrow><mrow><mn>1</mn><mo>/</mo><mi>r</mi></mrow></msup>
</mrow></math>""",
         note='The proposed constant <i>c</i><sub><i>g,n</i></sub> is explicit, positive and depends only on the two dimensions. For a curve on an abelian surface, the exponent is one.',
         links=[('Lean proof and replay','tree','formal'),('Geometric interpretation','blob','formal/Model.md')]),
    dict(folder='Strong-approximation-on-a-punctured-del-Pezzo-surface-of-degree-one-December-27-2026',
         slug='strong-approximation-del-pezzo', key='Zeng2026DelPezzo',
         summary='How to preserve strong approximation off the same places when a rational point is removed, even at a critical point of both conic fibrations.',
         status='Coordinate theorem checked in Lean',
         verification='Lean checks the coordinate formulation. Section 7 explains the geometric and adelic identifications that connect it to the intrinsic theorem. Those identifications remain outside the formal check.',
         theorem='Main theorem', pages=12,
         result="""Let <i>X</i> be a smooth projective geometrically integral del Pezzo surface of degree one over a number field <i>k</i>. Assume it admits two conic fibrations over <i>k</i> with smooth conics as generic fibres and positive intersection of their geometric fibre classes. Let <i>S</i> be a finite set of places containing the archimedean places. For any <i>P</i> ∈ <i>X</i>(<i>k</i>), put <i>U</i> = <i>X</i> ∖ {<i>P</i>}.""",
         formula="""<math display="block" aria-label="Density of the rational points of X off S implies density of the rational points of U off S."><mrow>
<mi mathvariant="normal">cl</mi><mo>(</mo><mrow><mi>X</mi><mo>(</mo><mi>k</mi><mo>)</mo></mrow><mo>)</mo><mo>=</mo><mi>X</mi><mo>(</mo><msubsup><mi>𝔸</mi><mi>k</mi><mi>S</mi></msubsup><mo>)</mo>
<mo>⟹</mo><mi mathvariant="normal">cl</mi><mo>(</mo><mrow><mi>U</mi><mo>(</mo><mi>k</mi><mo>)</mo></mrow><mo>)</mo><mo>=</mo><mi>U</mi><mo>(</mo><msubsup><mi>𝔸</mi><mi>k</mi><mi>S</mi></msubsup><mo>)</mo>
</mrow></math>""",
         note='Here cl denotes closure in the respective adelic topology. The excluded places stay fixed. Both fibrations may be critical at the removed point.',
         links=[('Lean proof','tree','formal'),('Geometric interpretation','blob','formal/Model.md')]),
    dict(folder='Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026',
         slug='period-nine-quotient', key='Zeng2026PeriodNine',
         summary='Two plane charts at each of four primes certify smooth reduction of the integral affine quotient of the period-nine dynatomic curve.',
         status='Algebraic theorem checked in Lean',
         verification='Lean checks the algebraic smoothness assertions for the four special fibres. A separate arithmetic checker verifies nine charts, four covers and six local tests.',
         theorem='Main theorem', pages=8,
         result="""For <i>f</i><sub><i>c</i></sub>(<i>x</i>) = <i>x</i>² + <i>c</i>, let <i>x</i><sub><i>i</i></sub> be the <i>i</i>th iterate applied to <i>x</i>. Put Φ<sub>9</sub> = (<i>x</i><sub>9</sub> − <i>x</i>)/(<i>x</i><sub>3</sub> − <i>x</i>) and <i>R</i> = ℤ[<i>c</i>, <i>x</i>]/(Φ<sub>9</sub>). The cyclic group <i>C</i><sub>9</sub> acts by iteration. For each <i>p</i> ∈ {3, 7, 19, 73}, the following affine scheme is smooth over 𝔽<sub><i>p</i></sub>.""",
         formula="""<math display="block" aria-label="Spectrum of the tensor product of the prime field and the ring of invariants over the integers."><mrow>
<mi>Spec</mi><mo>(</mo><msub><mi>𝔽</mi><mi>p</mi></msub><msub><mo>⊗</mo><mi>ℤ</mi></msub><msup><mi>R</mi><msub><mi>C</mi><mn>9</mn></msub></msup><mo>)</mo>
</mrow></math>""",
         note='The quotient is formed over the integers before passing to the prime field. This statement concerns the affine model. It makes no claim about reduction of a compactification.',
         links=[('Lean proof','tree','formal'),('Arithmetic certificates','tree','certificates')])
]

EXPR = {
    'y^2=x^7-x-1':'<i>y</i>² = <i>x</i>⁷ − <i>x</i> − 1',
    'x\\mapsto x^2+c':'<i>x</i> ↦ <i>x</i>² + <i>c</i>', '\\mathbf Z[c]':'ℤ[<i>c</i>]',
    '(A,L)':'(<i>A</i>, <i>L</i>)', 'r>0':'<i>r</i> &gt; 0',
    r'\mu_L(V)\ge c_{g,n}(\deg_L A/\deg_L V)^{1/r}':
        '<i>μ</i><sub><i>L</i></sub>(<i>V</i>) ≥ <i>c</i><sub><i>g,n</i></sub> (deg<sub><i>L</i></sub> <i>A</i> / deg<sub><i>L</i></sub> <i>V</i>)<sup>1/<i>r</i></sup>',
}


def math_token(m):
    expr = m[1]
    if expr in EXPR:
        return EXPR[expr]
    if re.fullmatch('[a-zA-Z]', expr):
        return f'<i>{expr}</i>'
    if re.fullmatch('[0-9,]+', expr):
        return expr.replace(',', ', ')
    raise ValueError(f'Supply an accessible HTML rendering for {expr}')


def bibliography(p):
    return f"""@misc{{{p['key']},
  author = {{Zeng, Jinhong}},
  title = {{{{{p['title']}}}}},
  year = {{{p['date'][:4]}}},
  url = {{{p['url']}}},
  note = {{AI-generated preprint}}
}}
"""


def read_paper(entry):
    source = ROOT / 'preprints' / entry['folder']
    rec = json.loads((source / 'result.json').read_text('utf8'))
    assert rec['id'] == entry['folder'] and rec['author'] == AUTHOR
    abstract = (source / 'paper.md').read_text('utf8').split('**Abstract.** ', 1)[1].split('\n\n')[0]
    day = dt.date.fromisoformat(rec['date'])
    p = dict(rec, **entry)
    p.update(url=HOME + p['slug'] + '/', date_label=f'{day.day} {day:%B %Y}',
             abstract=re.sub(r'\$([^$]+)\$', math_token, abstract.replace("'", "’")),
             pdf=(source / 'paper.pdf').read_bytes())
    return p


ARROW = '<svg aria-hidden="true" viewBox="0 0 16 16" class="arrow"><path d="M3 13 13 3M4 3h9v9"/></svg>'
DOWNLOAD = '<svg aria-hidden="true" viewBox="0 0 18 18" class="arrow"><path d="M9 1v11m-5-5 5 5 5-5M2 12v4h14v-4"/></svg>'
BACK = '<svg aria-hidden="true" viewBox="0 0 18 18" class="arrow"><path d="M16 9H2m6-6L2 9l6 6"/></svg>'
FRAME = Template("""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>$title</title>
<meta name="author" content="$author">
<meta name="description" content="$description">
<link rel="canonical" href="$canonical">
<link rel="icon" href="$prefix/assets/mark.svg" type="image/svg+xml">
<link rel="stylesheet" href="$prefix/assets/site.css">
<meta property="og:type" content="$kind">
<meta property="og:title" content="$ogtitle">
<meta property="og:description" content="$description">
<meta property="og:site_name" content="$site">
<meta property="og:url" content="$canonical">
$extra
<script type="application/ld+json">$schema</script>
</head>
<body>
<a class="skip" href="#content">Skip to content</a>
<header><div class="wrap bar">
<a class="byline" href="$prefix/">$mark$author</a>
<nav aria-label="Main"><a href="$prefix/#preprints">Preprints</a><a href="$prefix/#verification">Verification</a><a href="$github">GitHub $arrow</a></nav>
</div></header>
<main id="content" class="wrap">
$content
</main>
<footer><div class="wrap bar">
<a href="$prefix/">$author</a>
<div class="links"><a href="$prefix/papers.bib" download>All citations $download</a><a href="$github/blob/main/history.md">History $arrow</a></div>
</div></footer>
</body>
</html>
""")


def page(title, description, body, data, p=None):
    canonical = p['url'] if p else HOME
    extra = ''
    if p:
        tags = dict(citation_title=title, citation_author='Zeng, Jinhong',
                    citation_publication_date=p['date'].replace('-', '/'),
                    citation_pdf_url=canonical+'paper.pdf',
                    citation_abstract_html_url=canonical, citation_language='en')
        extra = '\n'.join(f'<meta name="{k}" content="{escape(v)}">' for k,v in tags.items())
        extra += '\n<script defer src="../assets/citation.js"></script>'
    return FRAME.substitute(
        title=escape(title)+' | '+AUTHOR, author=AUTHOR, description=escape(description),
        canonical=canonical, prefix='..' if p else '.', kind='article' if p else 'website',
        ogtitle=escape(title), site=SITE_NAME, extra=extra,
        schema=json.dumps({'@context':'https://schema.org', **data},ensure_ascii=False).replace('<',r'\u003c'),
        github=GITHUB, arrow=ARROW, download=DOWNLOAD, content=body,
        mark=(SITE / 'assets/mark.svg').read_text('utf8').replace('<svg ', '<svg aria-hidden="true" width="42" height="42" '))


def index(papers):
    entries = []
    items = []
    for i,p in enumerate(papers,1):
        field, title = escape(p['field']), escape(p['title'])
        path = './'+p['slug']+'/'
        entries.append(f"""<article class="entry">
<div class="meta"><time datetime="{p['date']}">{p['date_label']}</time><span>{field}</span></div>
<div class="entrymain">
<h3><a href="{path}">{title}</a></h3>
<p>{escape(p['summary'])}</p>
<div class="reading"><a href="{path}">Read preprint <span aria-hidden="true">→</span></a>
<a href="{path}paper.pdf" aria-label="PDF of {title}">PDF {ARROW}</a></div></div>
</article>""")
        items.append({'@type':'ListItem','position':i,'name':p['title'],'url':p['url']})
    statuses = ''.join(f"""<li><a href="./{p['slug']}/#verification">{name}</a>
<span>{p['status']}</span></li>""" for p,name in zip(papers, ['Ordinary reduction','Effective Bogomolov','Punctured del Pezzo surface','Period-nine quotient']))
    body = f"""<section class="hero" aria-labelledby="heading">
<h1 id="heading">Mathematical papers <em>and proofs</em></h1>
<p>Preprints in arithmetic geometry and dynamics, with Lean formalizations and computational evidence.</p>
</section>
<section id="preprints" aria-labelledby="papers">
<div class="sectionhead"><h2 id="papers">Preprints</h2>
<a class="textlink" href="./papers.bib" download>Download BibTeX {DOWNLOAD}</a></div>
{''.join(entries)}
</section>
<section class="verification" id="verification">
<div><h2>Verification</h2>
<p>These are AI-generated preprints by Jinhong Zeng. The records distinguish the statements checked in Lean from the remaining steps.</p>
<a class="textlink" href="{GITHUB}/blob/main/lean/README.md">Lean proof index {ARROW}</a></div>
<ul>{statuses}</ul>
</section>"""
    description = 'Mathematical preprints by Jinhong Zeng in arithmetic geometry and dynamics. Read the papers, download PDFs and BibTeX, and inspect the Lean verification records.'
    return page(SITE_NAME, description, body, {'@type':'CollectionPage','name':SITE_NAME,'url':HOME,
        'author':{'@type':'Person','name':AUTHOR}, 'mainEntity':{'@type':'ItemList','itemListElement':items}})


def detail(p):
    def link(label,kind,resource):
        ref = f'{GITHUB}/{kind}/main/preprints/{p["folder"]}/{resource}'
        return f'<a href="{escape(ref)}">{label} {ARROW}</a>'
    links = ''.join(link(*x) for x in [
        ('LaTeX source','tree','build'),('Markdown','blob','paper.md'),('Original question','blob','Problem.md'),
        *p['links'],('Verification record','blob','REVIEW.md')])
    title = escape(p['title'])
    body = f"""<article class="paper">
<a class="back" href="../#preprints">{BACK} All preprints</a>
<div class="mast">
<div class="kicker">{escape(p['field'])} <span>·</span> <time datetime="{p['date']}">{p['date_label']}</time></div>
<h1>{title}</h1>
<p class="author">{AUTHOR} <span>AI-generated preprint</span></p>
<div class="actions"><a class="pdf" href="paper.pdf">Read PDF {ARROW}</a>
<a class="textlink" href="#citation">Cite this paper</a><span>{p['pages']} pages</span></div>
</div>
<div class="readinggrid">
<div class="maintext">
<section><h2>Abstract</h2><p>{p['abstract']}</p></section>
<section><h2>{p['theorem']}</h2><p>{p['result']}</p>
<div class="formula">{p['formula']}</div><p>{p['note']}</p></section>
<section id="citation"><h2>Citation</h2>
<p>{AUTHOR}. <cite>{title}</cite>. AI-generated preprint, {p['date_label']}.</p>
<div class="citebar"><a class="textlink" href="citation.bib" download>Download BibTeX {DOWNLOAD}</a>
<button id="copy" type="button" hidden>Copy BibTeX</button><span class="sr" id="notice" role="status"></span></div>
<pre tabindex="0"><code id="bibtex">{escape(bibliography(p).strip())}</code></pre></section>
</div>
<aside aria-label="Proof status and resources">
<section id="verification"><h2>Verification</h2><p>{escape(p['verification'])}</p></section>
<section><h2>Resources</h2><div class="resources">{links}</div></section>
</aside>
</div>
</article>"""
    data = {'@type':'ScholarlyArticle','name':p['title'],'headline':p['title'],'url':p['url'],
            'author':{'@type':'Person','name':AUTHOR},'datePublished':p['date'],
            'inLanguage':'en','isAccessibleForFree':True,'creativeWorkStatus':'Preprint',
            'description':p['summary'], 'about':p['field'],
            'encoding':{'@type':'MediaObject','contentUrl':p['url']+'paper.pdf','encodingFormat':'application/pdf'}}
    return page(p['title'],p['summary'],body,data,p)


def outputs():
    papers = sorted(map(read_paper,PAPERS),key=lambda p:p['date'],reverse=True)
    yield '.nojekyll', b''
    yield 'index.html', index(papers)
    yield 'papers.bib', '\n'.join(map(bibliography,papers))
    urls = [HOME]
    for p in papers:
        path = p['slug']+'/'
        yield path+'index.html',detail(p)
        yield path+'citation.bib',bibliography(p)
        yield path+'paper.pdf',p['pdf']
        urls.append(p['url'])
    records = '\n'.join(f'  <url><loc>{u}</loc></url>' for u in urls)
    yield 'sitemap.xml', f"""<?xml version="1.0" encoding="UTF-8"?>
<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">
{records}
</urlset>
"""


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for name,value in outputs():
        path = SITE/name
        expected = value if isinstance(value,bytes) else value.encode()
        if args.check:
            if not path.is_file() or path.read_bytes()!=expected:
                raise SystemExit(f'Stale or absent {name}. Run python -B build_site.py')
        else:
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_bytes(expected)
    print(f"{'Checked' if args.check else 'Built'} {len(PAPERS)} preprint pages, PDFs, citations, index and sitemap.")
