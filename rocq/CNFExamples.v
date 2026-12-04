Require Import Leo.CNFReflection.
From Ltac2 Require Import Ltac2.

Section Examples.
Variables a b c : Prop.

Lemma de_morgan : ~ (a /\ ~ b) -> ~ a \/ b.
Proof. cnf_reflection (). Qed.

Lemma implication : (a -> b) -> ~ a \/ b.
Proof. cnf_reflection (). Qed.

Lemma negated_implication : ~ (a -> b) -> a /\ ~ b.
Proof. cnf_reflection (). Qed.

Lemma distribution : a \/ (b /\ c) -> (a \/ b) /\ (a \/ c).
Proof. cnf_reflection (). Qed.

Lemma nested_negation :
    ~ (a \/ (b /\ (a -> a))) -> ~ a /\ (~ b \/ (a /\ ~ a)).
Proof. cnf_reflection (). Qed.

(* A nondependent universal over a type must not be confused with implication. *)
Lemma vacuous_quantifier :
    ~ ((forall _ : nat, a) /\ b) -> ~ (forall _ : nat, a) \/ ~ b.
Proof. cnf_reflection (). Qed.

Definition named_formula : Prop := ~ (a /\ ~ b).
Lemma transparent_abbreviation : named_formula -> ~ a \/ b.
Proof. cnf_reflection (). Qed.

(* The tactic must not accept a bridge with different computed normal forms. *)
Goal a -> b.
Proof. Fail cnf_reflection (). Abort.
End Examples.

Section QuantifiedLeaves.
Variable carrier : Type.
Variable p : carrier -> Prop.
Variable q : Prop.

Lemma quantified_leaf :
    ~ ((forall x : carrier, p x) \/ q) ->
    ~ (forall x : carrier, p x) /\ ~ q.
Proof. cnf_reflection (). Qed.

Lemma implication_to_false_is_quantifier :
    ~ ((forall _ : carrier, False) /\ q) ->
    ~ (forall _ : carrier, False) \/ ~ q.
Proof. cnf_reflection (). Qed.
End QuantifiedLeaves.

Print Assumptions distribution.

(* Generated proof declarations use the inhabited proposition carrier o.
   Its sort must reduce to Prop before recognizing negation/implication. *)
Section EncodedLeaves.
Variables encoded_a encoded_b : Prop.

Lemma encoded_implication : (encoded_a -> encoded_b) -> ~ encoded_a \/ encoded_b.
Proof. cnf_reflection (). Qed.

Lemma encoded_negation : ~ (encoded_a /\ encoded_b) -> ~ encoded_a \/ ~ encoded_b.
Proof. cnf_reflection (). Qed.
End EncodedLeaves.
