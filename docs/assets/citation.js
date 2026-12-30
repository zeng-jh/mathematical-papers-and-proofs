const copy = document.getElementById('copy');
if (copy && navigator.clipboard) {
  copy.hidden = false;
  let reset;
  copy.addEventListener('click', async () => {
    const bib = document.getElementById('bibtex');
    let message;
    try {
      await navigator.clipboard.writeText(bib.textContent);
      message = 'Copied';
    } catch {
      const selection = window.getSelection();
      selection.selectAllChildren(bib);
      message = 'Selected — use Ctrl+C or ⌘C';
    }
    copy.textContent = message;
    document.getElementById('notice').textContent = message;
    clearTimeout(reset);
    reset = setTimeout(() => { copy.textContent = 'Copy BibTeX'; }, 2600);
  });
}
