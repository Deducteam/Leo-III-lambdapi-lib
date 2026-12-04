Require Export Lambdapi.mapping.

Fixpoint lp_insertBot (xs : list Prop) (n : nat) : list Prop :=
  match xs, n with
  | nil, O => cons False nil
  | nil, S _ => nil
  | cons x xs', O => cons False (cons x xs')
  | cons x xs', S n' => cons x (lp_insertBot xs' n')
  end.

Fixpoint lp_insertBots (xs : list Prop) (ns : list nat) : list Prop :=
  match ns with
  | nil => xs
  | cons n ns' => lp_insertBots (lp_insertBot xs n) ns'
  end.
