/* 
---------------------------------------------------------------------------
Library on proving normalization to CNF by reflection
---------------------------------------------------------------------------

Overview
--------
This file verifies the Boolean transformations in Leo-III clausification
using proof by reflection:

  1. Formulas from the standard library are reified into a 
     dedicated representation.
  2. NNF is computed with a polarity argument, then its tree is translated
     directly to the syntax used by the distributivity stage.
  3. Distributivity computes a list of clauses, interpreted back into Prop.
  4. Correctness theorems connect computation with logical equivalence.


Clausification Phases
---------------------

The clausification pipeline is decomposed into independent transformations:

** 1. Negation Normal Form (NNF)
     - Push negations inward (De Morgan, double negation elimination)
     - Eliminate implications
     - Quantified propositions remain atomic leaves

** 2. Distributivity
     - Rewrite disjunctions over conjunctions
     - Construct conjunctions of disjunctions

Each phase is verified independently via reflection lemmas.


Contents
--------

  • NNF syntax, reification, denotation, normalization
  • Proof of semantic correctness for NNF
  • Distributivity encoding using list-based constructions
  • Proof of semantic correctness for distributivity
  • Small application examples


Notes
-----

Leo-III uses bool_bridge to verify Boolean implication steps by checking
equality of the computed normal forms. Quantifier transformations are
verified separately, outside this Boolean normalization.

---------------------------------------------------------------------------
*/

// The syntax, computations and correctness proofs are defined in CNFCore.lp.
// This interface retains LP proposition reification, examples and bool_bridge.
require open Stdlib.Conj Leo-III-lambdapi-lib.CNFeq Leo-III-lambdapi-lib.CNFCore;

// Symbols used in examples
symbol a : Prop;
symbol b : Prop;
symbol c : Prop;
symbol d : Prop;
symbol e : Prop;
symbol p: τ ι → Prop;


sequential symbol nnf_reify: Prop → nnf_prop;
rule nnf_reify ($x ∧ $y) ↪ (nnf_And (nnf_reify $x) (nnf_reify $y))
with nnf_reify ($x ∨ $y) ↪ (nnf_OR (nnf_reify $x) (nnf_reify $y))
with nnf_reify ($x ⇒ ⊥) ↪  (nnf_Neg (nnf_reify $x)) 
with nnf_reify ($x ⇒ $y) ↪ (nnf_Impl (nnf_reify $x) (nnf_reify $y))
with nnf_reify $x ↪ (nnf_Other $x);


sequential symbol dist_reify: Prop → dist_prop;
rule dist_reify ($x ∧ $y) ↪ (dist_And (dist_reify $x) (dist_reify $y))
with dist_reify ($x ∨ $y) ↪ (dist_Or (dist_reify $x) (dist_reify $y))
with dist_reify $x ↪ (dist_Other $x);


// Application Example:

symbol nnf_example_0 : π ((¬ (a ∨ b ∧ (a ⇒ a))) = ((¬ a) ∧ ((¬ b) ∨ (a ∧ (¬ a))))) ≔
begin

    have H0: π ((¬ (a ∨ b ∧ (a ⇒ a))) = (nnf_denote (nnf_reify (¬ (a ∨ b ∧ (a ⇒ a))))))
        {reflexivity};
    rewrite H0;
    rewrite .[x in x = _] nnf_correct;
    reflexivity; 
end;


// Application Example

symbol dist_example_0 : π ((a ∨ b ∨ c ∨ (d ∧ e)) = ((a ∨ (b ∨ (c ∨ d))) ∧ (a ∨ (b ∨ (c ∨ e))))) ≔
begin

    have H0: π ((a ∨ b ∨ c ∨ (d ∧ e)) = (dist_denote (dist_reify (a ∨ b ∨ c ∨ (d ∧ e)))))
        {reflexivity};
    rewrite H0;
    rewrite .[x in x = _] dist_correct;
    reflexivity; 
end;



/******************************************************************************
*  Combined Boolean Normal Form
******************************************************************************/

// Keep the proposition-valued NNF entry point for existing callers, but the
// combined normalizer below passes the NNF tree directly to distributivity.
symbol bool_nnf (p : Prop) ≔ nnf_denote (nnf (nnf_reify p));
symbol bool_nf (p : Prop) ≔
  dist_denote (dist_conj (dist (nnf_to_dist (nnf (nnf_reify p)))));

opaque symbol bool_nf_correct (p : Prop) : π (p = bool_nf p) ≔
  ind_eq (nnf_correct (nnf_reify p)) (λ x, x = bool_nf p)
    (ind_eq (nnf_to_dist_correct (nnf (nnf_reify p))) (λ x, x = bool_nf p)
      (dist_correct (nnf_to_dist (nnf (nnf_reify p)))));

opaque symbol bool_bridge (p q : Prop) (same : π (bool_nf p = bool_nf q)) :
  π (p ⇒ q) ≔
  λ h, ind_eq (bool_nf_correct q) (λ x, x)
    (ind_eq (eq_sym same) (λ x, x)
      (ind_eq (eq_sym (bool_nf_correct p)) (λ x, x) h));
