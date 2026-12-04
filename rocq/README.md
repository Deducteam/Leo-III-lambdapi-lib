# Rocq translation

Install/build the matching Lambdapi standard library and its native Rocq bundle
first. Both Lambdapi and Rocq must be on PATH; use a UTF-8 locale.

From the package root:

```sh
gmake install                  # Original LP package; GNU Make is required
make -C rocq                   # Native export and compilation
make -C rocq install           # Install native modules and export support
```

The native Makefile defaults to the installed stdlib bundle at
`$(rocq c -where)/user-contrib/Lambdapi`. For a built source checkout or custom
installation, supply its native bundle directory explicitly:

```sh
make -C rocq STDLIB=/path/to/lambdapi-stdlib/rocq
make -C rocq install STDLIB=/path/to/lambdapi-stdlib/rocq
```

Unlike the proof-package template's source override, this STDLIB variable points
directly to the directory containing encoding.lp, mapping.lp and the compiled
Lambdapi modules. Library paths must not contain whitespace.

Native installation uses `$(rocq c -where)/user-contrib/Leo` by default, based on
the selected Rocq rather than the active opam switch. Override the destination
with `COQLIBINSTALL=/path/to/user-contrib`. For a custom destination, expose the
parent directory through ROCQPATH for clients. Matching compiled libraries must
be rebuilt after changing Rocq versions.

## Modules and correspondence

- CNFCore.lp contains the syntax, normalization computations and unchanged
  correctness proofs moved out of CNF.lp. Constructors/computations map to the
  handwritten native CNFComputations.v; proofs are exported as CNFCore.v.
- CNF.lp retains proposition reification and bool_bridge with its existing public
  interface. It is LP-checked but not exported as a native module.
- CNFReflection.v reifies native propositions and constructs checked Boolean
  implications using the normalization correctness theorem. Its lp_bool_bridge
  parsing notation consumes the LP equality-certificate argument syntactically
  and reconstructs the native implication. Generated proof bodies need no edits.
- mapping-leo.lp adds Leo alignments to the stdlib mapping; mapping.lp and all
  renaming tables are generated build output.
- proof-renaming.sed supplies extra names for generated proof packages (quotes,
  slashes and reserved if). The static proof Makefile applies the stdlib table
  followed by this table to target names, retaining original LP mapping keys.
- CNFExamples.v checks representative Boolean transformations and rejection of an
  invalid bridge.

Direct users of syntax/correctness names moved from CNF must now import CNFCore
and update explicit qualifications. Existing CNF.bool_bridge callers keep their
names and signatures. LP-only UserTactic commands are elaborated before export;
executable tactic values and arbitrary direct LP reifier calls have no native
implementation supplied here.

The six translated library modules are EPrules, CNFeq, MetaTheorems, Miniscoping,
TptpArithmatic and CNFCore. Together with mapping, computations, reflection and
examples, ten native modules compile. No new proof axioms or admissions are
introduced. TptpArithmatic retains its 16 source assumptions; inherited classical
and extensionality principles come from the standard-library correspondence.

The install target includes compiled native objects and prepared LP sources,
caches, DK exports and shared mappings/renamings. These are needed by downstream
package export; installing native objects alone is insufficient. Root LP install
uses a flat temporary package to keep native configuration files out of the LP
installer's recursive traversal. Private local experiment files are not part of
this translation or its native module list.
