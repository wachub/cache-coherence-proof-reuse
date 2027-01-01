.PHONY: pdf verify full clean
pdf:
	latexmk -pdf -file-line-error -halt-on-error -interaction=nonstopmode main.tex

# Each local replay has a unique raw-output directory; old logs are preserved.
verify:
	bash scripts/run_evidence.sh "proof-output/cav-local/$$(date -u +%Y%m%dT%H%M%S)-$$$$"
	$(MAKE) pdf

full:
	CAV_FULL_OUTPUT="proof-output/cav-local/full-$$(date -u +%Y%m%dT%H%M%S)-$$$$" bash scripts/run_full_replay.sh

clean:
	latexmk -c main.tex
