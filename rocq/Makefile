# Leo library adaptation of Frederic Blanqui's stdlib rocq/Makefile.
MAKEFLAGS += -r -k -j$(shell nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 1)
.DEFAULT_GOAL := default
.DELETE_ON_ERROR:

ROCQ ?= rocq
STDLIB ?= $(shell $(ROCQ) c -where)/user-contrib/Lambdapi
LPFILES := $(notdir $(wildcard ../*.lp))
MODULES := EPrules CNFeq MetaTheorems Miniscoping TptpArithmatic CNFCore
DKFILES := $(addsuffix .dk,$(MODULES))
VFILES := $(addsuffix .v,$(MODULES))
STDLIB_MODULES := $(basename $(notdir $(wildcard $(STDLIB)/*.dk)))
PROJECT_FILES := mapping.v CNFComputations.v $(VFILES) CNFReflection.v CNFExamples.v

.PHONY: default lp dk v vo
default:
	$(MAKE) lp
	$(MAKE) dk
	$(MAKE) v
	$(MAKE) vo

lp: lambdapi.pkg $(LPFILES)

lambdapi.pkg: ../lambdapi.pkg
	sed 's/Leo-III-lambdapi-lib/Leo/g' $< > $@

%.lp: ../%.lp Makefile
	sed -e 's/^\([[:space:]]*\)opaque /\1/' -e 's/Stdlib\./Lambdapi./g' -e 's/Leo-III-lambdapi-lib\./Leo./g' -e 's/\.Set\([ ;]\)/.Sets\1/' -e 's/\.Prop\([ ;]\)/.Props\1/' $< > $@

dk: $(DKFILES)

$(DKFILES): %.dk: %.lp $(LPFILES) lambdapi.pkg
	lambdapi export -o dk -w -v 0 --map-dir=Lambdapi:$(abspath $(STDLIB)) $< > $@

mapping.lp: mapping-leo.lp $(STDLIB)/mapping.lp
	cat $(STDLIB)/mapping.lp mapping-leo.lp > $@

EXPORT = lambdapi export -w -v 0 -o stt_rocq --encoding $(STDLIB)/encoding.lp --mapping mapping.lp

names/%.invalid: %.dk mapping.lp $(STDLIB)/encoding.lp
	@mkdir -p names
	@$(EXPORT) --only-check-names $< > $@

names/invalid: $(addprefix names/,$(addsuffix .invalid,$(MODULES)))
	@cat $^ | LC_ALL=C sort -u > $@

renaming.lp: names/invalid $(STDLIB)/renaming.lp $(STDLIB)/renaming $(STDLIB)/renaming.sed
	@$(STDLIB)/renaming < names/invalid > renaming-local.lp
	@cat $(STDLIB)/renaming.lp renaming-local.lp | LC_ALL=C sort -u > $@

v: $(VFILES)

$(VFILES): %.v: %.dk mapping.lp renaming.lp $(STDLIB)/encoding.lp
	@$(EXPORT) --requiring $(if $(filter CNFCore,$*),Leo.CNFComputations,Leo.mapping) --use-notations --renaming renaming.lp $< > $@.tmp
	@sed $(foreach module,$(STDLIB_MODULES),-e 's/^Require Leo\.$(module)\.$$/Require Lambdapi.$(module)./') $@.tmp > $@
	@rm $@.tmp

_CoqProject: Makefile
	@printf '%s\n' '-R $(STDLIB) Lambdapi' '-R . Leo' $(PROJECT_FILES) > $@

rocq.mk: _CoqProject $(PROJECT_FILES)
	rocq makefile -f _CoqProject -o $@

vo: rocq.mk
	$(MAKE) -f rocq.mk

COQLIBINSTALL ?= $(shell $(ROCQ) c -where)/user-contrib

.PHONY: install
install: default
	lambdapi check -c -v 0 --map-dir=Lambdapi:$(abspath $(STDLIB)) $(LPFILES)
	$(MAKE) -f rocq.mk install COQLIBINSTALL="$(COQLIBINSTALL)"
	install -d "$(COQLIBINSTALL)/Leo"
	cp -p lambdapi.pkg $(LPFILES) $(LPFILES:%.lp=%.lpo) $(DKFILES) mapping.lp renaming.lp proof-renaming.sed "$(COQLIBINSTALL)/Leo/"
