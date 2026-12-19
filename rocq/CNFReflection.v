Require Export Leo.CNFComputations Leo.CNFCore.

(* The two stages still compute separately. Only the boundary between them
   changes: it carries syntax, with interpretation performed at the end. *)
Definition cnf_normal_form (f : nnf_prop) : Prop :=
  dist_denote (dist_conj (dist (nnf_to_dist (nnf f)))).

(* Compose the automatically translated proofs; do not reprove normalization
   in Rocq. The explicit syntax argument replaces the Prop-based LP reifier. *)
Definition cnf_normal_form_correct (f : nnf_prop) :
    nnf_denote f = cnf_normal_form f :=
  Logic.eq_trans (nnf_correct f)
    (Logic.eq_trans (nnf_to_dist_correct (nnf f))
      (dist_correct (nnf_to_dist (nnf f)))).

Lemma cnf_bridge (f g : nnf_prop)
    (same : cnf_normal_form f = cnf_normal_form g) :
    nnf_denote f -> nnf_denote g.
Proof.
  intros h.
  rewrite (cnf_normal_form_correct g).
  rewrite <- same.
  rewrite <- (cnf_normal_form_correct f).
  exact h.
Qed.

From Ltac2 Require Import Ltac2.

(* Reduction exposes transparent formula abbreviations. Quantifiers remain
   leaves: a Rocq arrow is an implication only when its domain is a proposition,
   rather than an arbitrary type used by a vacuous universal quantifier. *)
Ltac2 rec cnf_reify (p : constr) :=
  let p := eval hnf in $p in
  lazy_match! p with
  | ?a /\ ?b =>
      let ra := cnf_reify a in
      let rb := cnf_reify b in
      constr:(nnf_And $ra $rb)
  | ?a \/ ?b =>
      let ra := cnf_reify a in
      let rb := cnf_reify b in
      constr:(nnf_OR $ra $rb)
  | ?a -> False =>
      let sort := Constr.type a in
      (* Translated atoms may have carrier type o, definitionally Prop. *)
      let sort := eval hnf in $sort in
      lazy_match! sort with
      | Prop =>
          let ra := cnf_reify a in
          constr:(nnf_Neg $ra)
      | _ => constr:(nnf_Other $p)
      end
  | ?a -> ?b =>
      let sort := Constr.type a in
      let sort := eval hnf in $sort in
      lazy_match! sort with
      | Prop =>
          let ra := cnf_reify a in
          let rb := cnf_reify b in
          constr:(nnf_Impl $ra $rb)
      | _ => constr:(nnf_Other $p)
      end
  | _ => constr:(nnf_Other $p)
  end.

(* This constructs a theorem application with a hole for normal-form equality.
   Reflexivity fills that hole only if both computations agree. The kernel
   also checks that the interpretations of f and g match the original goal. *)
Ltac2 cnf_reflection () :=
  lazy_match! goal with
  | [ |- ?p -> ?q ] =>
      let f := cnf_reify p in
      let g := cnf_reify q in
      Control.refine (fun () => open_constr:(cnf_bridge $f $g _));
      reflexivity
  end.

(* The LP certificate argument is consumed before Rocq elaboration. Rebuild the
   implication from its two propositions, checking normalization in Rocq. *)
Notation "'lp_bool_bridge' p q certificate" :=
  ((ltac2:(cnf_reflection ())) : p -> q)
  (at level 10, p at level 9, q at level 9, certificate at level 9,
   only parsing).
