/* CNF syntax, normalization computations, and correctness proofs.
   Moved from CNF.lp without changing declarations or proof bodies.
   LP proposition reification and public bridges remain in CNF.lp. */

require open Stdlib.Conj Leo-III-lambdapi-lib.CNFeq;

/******************************************************************************
*  Negation Normal Form       
******************************************************************************/

// Setup

inductive nnf_prop: TYPE ≔
| nnf_Other: Prop → nnf_prop
| nnf_Neg: nnf_prop → nnf_prop
| nnf_And: nnf_prop → nnf_prop → nnf_prop
| nnf_OR: nnf_prop → nnf_prop → nnf_prop
| nnf_Impl: nnf_prop → nnf_prop → nnf_prop;

symbol nnf_propS: Set;
rule τ nnf_propS ↪ nnf_prop;

symbol nnf_denote (p: nnf_prop): Prop;
rule nnf_denote (nnf_And $x $y) ↪  (nnf_denote $x) ∧ (nnf_denote $y)
with nnf_denote (nnf_Neg $x) ↪  ¬ (nnf_denote $x)
with nnf_denote (nnf_OR $x $y) ↪  (nnf_denote $x) ∨ (nnf_denote $y)
with nnf_denote (nnf_Impl $x $y) ↪  (nnf_denote $x) ⇒ (nnf_denote $y)
with nnf_denote (nnf_Other $i) ↪ $i;

// Polarity records whether we normalize the formula or its negation. This lets
// every recursive call work on an existing child of the input formula.
inductive nnf_polarity : TYPE ≔
| nnf_positive : nnf_polarity
| nnf_negative : nnf_polarity;

symbol nnf_polarityS : Set;
rule τ nnf_polarityS ↪ nnf_polarity;

symbol nnf_flip : nnf_polarity → nnf_polarity;
rule nnf_flip nnf_positive ↪ nnf_negative
with nnf_flip nnf_negative ↪ nnf_positive;

symbol nnf_with_polarity : nnf_polarity → nnf_prop → nnf_prop;
rule nnf_with_polarity nnf_positive (nnf_Other $p) ↪ nnf_Other $p
with nnf_with_polarity nnf_negative (nnf_Other $p) ↪ nnf_Neg (nnf_Other $p)
with nnf_with_polarity $polarity (nnf_Neg $x) ↪
    nnf_with_polarity (nnf_flip $polarity) $x
with nnf_with_polarity nnf_positive (nnf_And $x $y) ↪
    nnf_And (nnf_with_polarity nnf_positive $x) (nnf_with_polarity nnf_positive $y)
with nnf_with_polarity nnf_negative (nnf_And $x $y) ↪
    nnf_OR (nnf_with_polarity nnf_negative $x) (nnf_with_polarity nnf_negative $y)
with nnf_with_polarity nnf_positive (nnf_OR $x $y) ↪
    nnf_OR (nnf_with_polarity nnf_positive $x) (nnf_with_polarity nnf_positive $y)
with nnf_with_polarity nnf_negative (nnf_OR $x $y) ↪
    nnf_And (nnf_with_polarity nnf_negative $x) (nnf_with_polarity nnf_negative $y)
with nnf_with_polarity nnf_positive (nnf_Impl $x $y) ↪
    nnf_OR (nnf_with_polarity nnf_negative $x) (nnf_with_polarity nnf_positive $y)
with nnf_with_polarity nnf_negative (nnf_Impl $x $y) ↪
    nnf_And (nnf_with_polarity nnf_positive $x) (nnf_with_polarity nnf_negative $y);

// Keep the original entry point for callers that normalize a formula positively.
symbol nnf (x : nnf_prop) ≔ nnf_with_polarity nnf_positive x;

// This interpretation is only used to state correctness for both polarities.
symbol nnf_polarity_denote : nnf_polarity → Prop → Prop;
rule nnf_polarity_denote nnf_positive $p ↪ $p
with nnf_polarity_denote nnf_negative $p ↪ ¬ $p;

// Induction on the formula gives both polarity cases for each child, so the
// negation case simply switches to the corresponding induction hypothesis.
symbol nnf_with_polarity_correct (x : nnf_prop) :
    π (∀ [nnf_polarityS] (λ polarity,
       nnf_polarity_denote polarity (nnf_denote x) =
       nnf_denote (nnf_with_polarity polarity x))) ≔
begin
    have ¬_exp : Π p, π ((p ⇒ ⊥) = ¬ p) {reflexivity};
    induction
        {assume p; induction
            {reflexivity}
            {reflexivity}}
        {assume x h; induction
            {refine h nnf_negative}
            {simplify; repeat rewrite ¬_exp;
             rewrite ¬¬ₑ_eq; refine h nnf_positive}}
        {assume x hx y hy; induction
            {simplify; rewrite left (hx nnf_positive); rewrite left (hy nnf_positive);
             reflexivity}
            {simplify; repeat rewrite ¬_exp;
             rewrite deMorgan_∧; rewrite left (hx nnf_negative);
             rewrite left (hy nnf_negative); reflexivity}}
        {assume x hx y hy; induction
            {simplify; rewrite left (hx nnf_positive); rewrite left (hy nnf_positive);
             reflexivity}
            {simplify; repeat rewrite ¬_exp;
             rewrite deMorgan_∨; rewrite left (hx nnf_negative);
             rewrite left (hy nnf_negative); reflexivity}}
        {assume x hx y hy; induction
            {simplify; repeat rewrite ¬_exp;
             rewrite ⇒=∨; rewrite left (hx nnf_negative);
             rewrite left (hy nnf_positive); reflexivity}
            {simplify; repeat rewrite ¬_exp;
             rewrite ⇒=∨; rewrite deMorgan_∨; rewrite ¬¬ₑ_eq;
             rewrite left (hx nnf_positive); rewrite left (hy nnf_negative);
             reflexivity}}
end;

// Preserve the original correctness statements as specializations of the new
// theorem; callers do not need to know about the polarity argument.
symbol nnf_correct x : π (nnf_denote x = nnf_denote (nnf x)) ≔
    nnf_with_polarity_correct x nnf_positive;

symbol nnf_denote_correct_Neg x :
    π ((¬ (nnf_denote (nnf x))) = (nnf_denote (nnf (nnf_Neg x)))) ≔
begin
    assume x;
    rewrite left (nnf_correct x);
    refine nnf_with_polarity_correct x nnf_negative;
end;


/******************************************************************************
*  Distributivity
******************************************************************************/

// Setup

inductive dist_prop : TYPE ≔
| dist_Other: Prop → dist_prop
| dist_And: dist_prop → dist_prop → dist_prop
| dist_Or: dist_prop → dist_prop → dist_prop;

symbol dist_prop_S: Set;
rule τ dist_prop_S ↪ dist_prop;

symbol dist_denote: dist_prop → Prop;
rule dist_denote (dist_And $x $y) ↪ (dist_denote $x) ∧ (dist_denote $y)
with dist_denote (dist_Or $x $y) ↪ (dist_denote $x) ∨ (dist_denote $y)
with dist_denote (dist_Other $x) ↪ $x;

// Translate the NNF tree directly instead of interpreting it into Prop and
// reifying it again. After normalization, negations only wrap atomic leaves
// and implications are absent. The remaining cases make the function total
// on nnf_prop and let us prove its meaning without a normal-form precondition.
symbol nnf_to_dist : nnf_prop → dist_prop;
rule nnf_to_dist (nnf_Other $p) ↪ dist_Other $p
with nnf_to_dist (nnf_And $x $y) ↪ dist_And (nnf_to_dist $x) (nnf_to_dist $y)
with nnf_to_dist (nnf_OR $x $y) ↪ dist_Or (nnf_to_dist $x) (nnf_to_dist $y)
with nnf_to_dist (nnf_Neg $x) ↪ dist_Other (¬ (dist_denote (nnf_to_dist $x)))
with nnf_to_dist (nnf_Impl $x $y) ↪
    dist_Other (dist_denote (nnf_to_dist $x) ⇒ dist_denote (nnf_to_dist $y));

symbol nnf_to_dist_correct (x : nnf_prop) :
    π (nnf_denote x = dist_denote (nnf_to_dist x)) ≔
begin
    induction
        {reflexivity}
        {assume x h; simplify; rewrite left h; reflexivity}
        {assume x hx y hy; simplify; rewrite left hx; rewrite left hy; reflexivity}
        {assume x hx y hy; simplify; rewrite left hx; rewrite left hy; reflexivity}
        {assume x hx y hy; simplify; rewrite left hx; rewrite left hy; reflexivity}
end;

symbol prepend_each [a] : 𝕃 a → 𝕃 (list a) → 𝕃 (list a);
rule prepend_each _ □ ↪ □
with prepend_each $x ($l0 ⸬ $l) ↪ ($x ++ $l0) ⸬ (prepend_each $x $l);
symbol cartesian_prepend [a] : 𝕃 (list a) → 𝕃 (list a) → 𝕃 (list a);
rule cartesian_prepend ($l0 ⸬ $l) $n ↪ (prepend_each $l0 $n) ++ (cartesian_prepend $l $n)
with cartesian_prepend □ _ ↪ □;

symbol dist_disj : 𝕃 dist_prop_S → dist_prop;
rule dist_disj ($l0 ⸬ ($l1 ⸬ $l)) ↪ dist_Or $l0 (dist_disj ($l1 ⸬ $l))
with dist_disj ($l0 ⸬ □) ↪ $l0
with dist_disj □ ↪ dist_Other ⊥;

symbol dist_conj : 𝕃 (list dist_prop_S) → dist_prop;
rule dist_conj ($l0 ⸬ ($l1 ⸬ $l)) ↪ dist_And (dist_disj $l0) (dist_conj ($l1 ⸬ $l))
with dist_conj ($l0 ⸬ □) ↪ (dist_disj $l0)
with dist_conj □ ↪ dist_Other ⊤;

symbol dist : dist_prop → 𝕃 (list dist_prop_S);
rule dist (dist_And $x $y) ↪ (dist $x) ++ (dist $y)
with dist (dist_Other $x) ↪ (((dist_Other $x) ⸬ □) ⸬ □)
with dist (dist_Or $x $y) ↪ cartesian_prepend (dist $x) (dist $y);

// Lemmas

symbol dist_denote_correct_∧ x y : 
    π (((dist_denote x) ∧ (dist_denote y)) = (dist_denote (dist_And x y)))≔
begin
    simplify; reflexivity;
end;

symbol dist_denote_correct_∨ x y : 
    π (((dist_denote x) ∨ (dist_denote y)) = (dist_denote (dist_Or x y)))≔
begin
    simplify; reflexivity;
end;

symbol dist_denote_correct_++ x y : 
    π ((dist_denote (dist_And (dist_conj x) (dist_conj y))) = (dist_denote (dist_conj (x ++ y))))≔
begin
    induction
        {simplify; assume x; rewrite ⊤∧; reflexivity}
        {assume x; induction
                {assume h0; induction
                    {simplify; rewrite ∧⊤; reflexivity}
                    {assume y l h1; simplify; reflexivity}}
                {simplify; assume y l h0 h1 n; rewrite left h1 n; rewrite ∧_assoc; 
                reflexivity}}
end;

symbol dist_denote_correct_⸬ x y : 
    π (dist_denote (dist_conj (x ⸬ y)) = dist_denote (dist_And (dist_disj x) (dist_conj y)))≔
begin
    induction
        {induction
            {simplify; rewrite ⊥∧; reflexivity}
            {assume x0 x1 h0; reflexivity}}
        {assume x l h0; induction
                {simplify; rewrite ∧⊤; reflexivity}
                {simplify; assume y n h1 ; reflexivity}}
end;

symbol prepend_each_add n0 n l: 
    π ((dist_denote (dist_conj (cartesian_prepend (n0 ⸬ n) l))) = (dist_denote (dist_conj (cartesian_prepend n l)) ∧ dist_denote (dist_conj (cartesian_prepend (n0 ⸬ n) l))))≔
begin
    assume n0 n l;
    refine propExt (dist_denote (dist_conj (cartesian_prepend (n0 ⸬ n) l))) (dist_denote (dist_conj (cartesian_prepend n l)) ∧ dist_denote (dist_conj (cartesian_prepend (n0 ⸬ n) l)))_ _ 
        {assume h0; refine ∧ᵢ _ h0; 
        have H0 : π ((dist_denote (dist_conj (cartesian_prepend (n0 ⸬ n) l))) ⇒ (dist_denote (dist_conj (cartesian_prepend n l))))
            {simplify cartesian_prepend; rewrite left dist_denote_correct_++; simplify; assume h1; refine ∧ₑ₂ h1};
        refine H0 h0}
        {assume h0; refine ∧ₑ₂ h0}
end;    

symbol dist_disj_corr_⸬ x y : 
    π ((dist_denote (dist_disj (x ⸬ y))) = (dist_denote x ∨ dist_denote (dist_disj y)))≔
begin
    assume x;
    induction
        {simplify; rewrite ∨⊥; reflexivity}
        {assume y0 y h0;
        simplify; reflexivity}
end;

symbol dist_disj_corr_++  x y : 
    π ((dist_denote (dist_disj (x ++ y))) = (dist_denote (dist_disj x) ∨ dist_denote (dist_disj y)))≔
begin
    induction
        {simplify; assume x; rewrite ⊥∨; reflexivity}
        {assume x0 x h0 y;
        simplify; rewrite dist_disj_corr_⸬; rewrite dist_disj_corr_⸬; rewrite h0;
        rewrite ∨_assoc;reflexivity}
end;

symbol cartesian_prepend_⸬_++ [a] (l0 : 𝕃 a) l n : 
    π ((cartesian_prepend (l0 ⸬ l) n) = (prepend_each l0 n) ++ (cartesian_prepend l n))≔
begin
    assume l0 l n; simplify;
    reflexivity
end;

symbol cartesian_prepend_empty [a] (x : 𝕃 (list a)) : 
    π ((cartesian_prepend x □) = □)≔
begin
    assume a;
    induction
        {simplify; reflexivity}
        {simplify; assume x y h; refine h}
end;

symbol cartesian_prepend_sym n l :
     π ((dist_denote (dist_conj (cartesian_prepend l n))) = dist_denote (dist_conj (cartesian_prepend n l))) ≔
begin
    induction
        {simplify; assume l; rewrite cartesian_prepend_empty; simplify; reflexivity}
        {assume l0 l h0; induction
            {rewrite cartesian_prepend_empty; simplify; 
            reflexivity}
            {assume n0 n h1; 
            rewrite cartesian_prepend_⸬_++; rewrite left dist_denote_correct_++; simplify dist_denote; rewrite h1; rewrite cartesian_prepend_⸬_++; 
            simplify prepend_each; rewrite dist_denote_correct_⸬; simplify dist_denote; rewrite left dist_denote_correct_++; simplify dist_denote;
            rewrite cartesian_prepend_⸬_++; rewrite left dist_denote_correct_++; simplify dist_denote; rewrite left h0 (n0 ⸬ n); rewrite cartesian_prepend_⸬_++; 
            simplify prepend_each; rewrite dist_denote_correct_⸬; simplify dist_denote; rewrite left dist_denote_correct_++; simplify dist_denote;
            rewrite h0 n; rewrite dist_disj_corr_++; rewrite dist_disj_corr_++; rewrite ∨_sym;
            have ∧_sym_3 : Π x, Π y, Π z, π ((x ∧ y ∧ z) = (y ∧ x ∧ z))
                {assume x y z; rewrite ∧_sym; rewrite ∧_assoc; rewrite .[x in (_ ∧ x) = _] ∧_sym; 
                reflexivity};
            rewrite ∧_assoc; rewrite ∧_assoc; rewrite .[x in (_ ∧ x) = _] ∧_sym_3; 
            reflexivity}} 
end;

symbol ∧_idem_l a b :
    π ((a ∧ (a ∧ b)) = (a ∧ b)) ≔
begin
    assume a b;
    refine propExt (a ∧ (a ∧ b)) (a ∧ b) _ _
        {assume h0; refine ∧ₑ₂ h0}
        {assume h0; refine ∧ᵢ (∧ₑ₁ h0) h0}
end;

symbol cartesian_prepend_double l0 n0 l n : 
    π (dist_denote ( dist_conj (cartesian_prepend (l0 ⸬ l) (n0 ⸬ n))) = dist_denote (dist_conj ((l0 ++ n0) ⸬ (cartesian_prepend (l0 ⸬ l) (n)) ++ (cartesian_prepend (l) (n0 ⸬ n)))))≔
begin
    assume l0 n0; assume l n; simplify; rewrite dist_denote_correct_⸬; rewrite dist_denote_correct_⸬; simplify dist_denote; simplify dist_denote;
    rewrite left dist_denote_correct_++; rewrite left dist_denote_correct_++; simplify dist_denote; simplify dist_denote; rewrite cartesian_prepend_sym; 
    rewrite left dist_denote_correct_++; simplify dist_denote; rewrite prepend_each_add; rewrite ∧_assoc;
    rewrite right cartesian_prepend_sym; rewrite right cartesian_prepend_sym; rewrite ∧_idem_l;
    reflexivity
end;

symbol ∧_asso a b : 
    π ((a ∧ (b ∧ a)) = (b ∧ a)) ≔
begin
    assume a b;
    refine propExt (a ∧ (b ∧ a)) (b ∧ a) _ _
        {assume h0; refine ∧ₑ₂ h0}
        {assume h0; refine ∧ᵢ (∧ₑ₂ h0) h0}
end;

symbol cartesian_prepend_correct x y : 
    π (dist_denote (dist_Or (dist_conj x) (dist_conj y)) = dist_denote (dist_conj (cartesian_prepend x y)))≔
begin
    induction
        {simplify; assume x; rewrite ⊤∨; reflexivity}
        {assume x; assume l h0;
            induction
                {simplify; rewrite ∨⊤; rewrite left (h0 □); simplify; rewrite ∨⊤; 
                reflexivity}
                {assume y z h1; simplify dist_denote; rewrite dist_denote_correct_⸬; rewrite dist_denote_correct_⸬; simplify dist_denote; 
                rewrite cartesian_prepend_double; rewrite dist_denote_correct_⸬; simplify dist_denote; rewrite left dist_denote_correct_++; 
                simplify dist_denote; rewrite left h1; rewrite left h0 (y ⸬ z); simplify dist_denote; rewrite dist_denote_correct_⸬; 
                rewrite dist_denote_correct_⸬; rewrite dist_disj_corr_++; simplify; rewrite ∧∨_dist_l; rewrite ∧∨_dist_l; 
                rewrite ∧∨_dist_r; rewrite ∧∨_dist_r; rewrite ∧_assoc; rewrite ∧_assoc; rewrite ∧_asso; 
                reflexivity}}
end;


// Correctness Theorem 

symbol dist_correct l : 
    π (dist_denote l = dist_denote (dist_conj (dist l)))≔
begin
    induction
        {simplify; reflexivity}
        {simplify; assume x0 h0 x1 h1; rewrite h0; rewrite h1; 
        rewrite dist_denote_correct_∧; rewrite dist_denote_correct_++;
        reflexivity}
        {simplify; assume x0 h0 x1 h1; rewrite h0; rewrite h1;
        rewrite dist_denote_correct_∨; rewrite cartesian_prepend_correct;
        reflexivity}
end;


