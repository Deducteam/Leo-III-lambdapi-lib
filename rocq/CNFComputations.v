Require Export Leo.mapping.

(* These are computational counterparts of the constructors and rewrite rules
   in CNFCore.lp. Correctness proofs belong to the automatically translated file. *)
Inductive nnf_prop : Type :=
| nnf_Other : Prop -> nnf_prop
| nnf_Neg : nnf_prop -> nnf_prop
| nnf_And : nnf_prop -> nnf_prop -> nnf_prop
| nnf_OR : nnf_prop -> nnf_prop -> nnf_prop
| nnf_Impl : nnf_prop -> nnf_prop -> nnf_prop.

Definition nnf_propS : Type' :=
  {| type := nnf_prop; el := nnf_Other True |}.

Fixpoint nnf_denote (x : nnf_prop) : Prop :=
  match x with
  | nnf_Other p => p
  | nnf_Neg x => ~ nnf_denote x
  | nnf_And x y => nnf_denote x /\ nnf_denote y
  | nnf_OR x y => nnf_denote x \/ nnf_denote y
  | nnf_Impl x y => nnf_denote x -> nnf_denote y
  end.

Inductive nnf_polarity : Type :=
| nnf_positive : nnf_polarity
| nnf_negative : nnf_polarity.

Definition nnf_polarityS : Type' :=
  {| type := nnf_polarity; el := nnf_positive |}.

Definition nnf_flip (polarity : nnf_polarity) : nnf_polarity :=
  match polarity with
  | nnf_positive => nnf_negative
  | nnf_negative => nnf_positive
  end.

(* Match on the formula first: even for an unknown polarity, a negation node
   must reduce by flipping polarity and descending into its existing child. *)
Fixpoint nnf_with_polarity (polarity : nnf_polarity) (x : nnf_prop)
    {struct x} : nnf_prop :=
  match x with
  | nnf_Other p =>
      match polarity with
      | nnf_positive => nnf_Other p
      | nnf_negative => nnf_Neg (nnf_Other p)
      end
  | nnf_Neg x => nnf_with_polarity (nnf_flip polarity) x
  | nnf_And x y =>
      match polarity with
      | nnf_positive => nnf_And
          (nnf_with_polarity nnf_positive x)
          (nnf_with_polarity nnf_positive y)
      | nnf_negative => nnf_OR
          (nnf_with_polarity nnf_negative x)
          (nnf_with_polarity nnf_negative y)
      end
  | nnf_OR x y =>
      match polarity with
      | nnf_positive => nnf_OR
          (nnf_with_polarity nnf_positive x)
          (nnf_with_polarity nnf_positive y)
      | nnf_negative => nnf_And
          (nnf_with_polarity nnf_negative x)
          (nnf_with_polarity nnf_negative y)
      end
  | nnf_Impl x y =>
      match polarity with
      | nnf_positive => nnf_OR
          (nnf_with_polarity nnf_negative x)
          (nnf_with_polarity nnf_positive y)
      | nnf_negative => nnf_And
          (nnf_with_polarity nnf_positive x)
          (nnf_with_polarity nnf_negative y)
      end
  end.

Definition nnf_polarity_denote (polarity : nnf_polarity) (p : Prop) : Prop :=
  match polarity with
  | nnf_positive => p
  | nnf_negative => ~ p
  end.

Inductive dist_prop : Type :=
| dist_Other : Prop -> dist_prop
| dist_And : dist_prop -> dist_prop -> dist_prop
| dist_Or : dist_prop -> dist_prop -> dist_prop.

Definition dist_prop_S : Type' :=
  {| type := dist_prop; el := dist_Other True |}.

Fixpoint dist_denote (x : dist_prop) : Prop :=
  match x with
  | dist_Other p => p
  | dist_And x y => dist_denote x /\ dist_denote y
  | dist_Or x y => dist_denote x \/ dist_denote y
  end.

(* The conversion is total on the input syntax, just as in CNF.lp. On an NNF
   result, the negation case only encounters atomic children; no reifier or
   syntax inspection of propositions is needed between the two stages. *)
Fixpoint nnf_to_dist (x : nnf_prop) : dist_prop :=
  match x with
  | nnf_Other p => dist_Other p
  | nnf_Neg x => dist_Other (~ dist_denote (nnf_to_dist x))
  | nnf_And x y => dist_And (nnf_to_dist x) (nnf_to_dist y)
  | nnf_OR x y => dist_Or (nnf_to_dist x) (nnf_to_dist y)
  | nnf_Impl x y =>
      dist_Other (dist_denote (nnf_to_dist x) -> dist_denote (nnf_to_dist y))
  end.

(* Keep the explicit HOL type-code parameter expected by the translated list
   operations. Its coercion to Type selects the corresponding Rocq carrier. *)
Fixpoint prepend_each (a : Type') (xs : list a) (ys : list (list a))
    {struct ys} : list (list a) :=
  match ys with
  | nil => nil
  | cons y ys => cons (app xs y) (prepend_each a xs ys)
  end.

Fixpoint cartesian_prepend (a : Type') (xs ys : list (list a))
    {struct xs} : list (list a) :=
  match xs with
  | nil => nil
  | cons x xs => app (prepend_each a x ys) (cartesian_prepend a xs ys)
  end.

(* A singleton is returned without adding a trailing disjunction with False.
   This preserves the precise computation used by the Lambdapi proof terms. *)
Fixpoint dist_disj (xs : list dist_prop) : dist_prop :=
  match xs with
  | nil => dist_Other False
  | cons x tail =>
      match tail with
      | nil => x
      | cons _ _ => dist_Or x (dist_disj tail)
      end
  end.

Fixpoint dist_conj (xs : list (list dist_prop)) : dist_prop :=
  match xs with
  | nil => dist_Other True
  | cons x tail =>
      match tail with
      | nil => dist_disj x
      | cons _ _ => dist_And (dist_disj x) (dist_conj tail)
      end
  end.

Fixpoint dist (x : dist_prop) : list (list dist_prop) :=
  match x with
  | dist_Other p => cons (cons (dist_Other p) nil) nil
  | dist_And x y => app (dist x) (dist y)
  | dist_Or x y => cartesian_prepend dist_prop_S (dist x) (dist y)
  end.
