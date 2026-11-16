/* 
---------------------------------------------------------------------------
Library on Meta-Theorems for Disjunctions and Conjunctions
---------------------------------------------------------------------------

This file contains lemmas for transforming disjunction and conjunction
proofs, including removing ⊥ from clauses, n-ary transformations, and
lifting a proof transformation through one side of a connective.
---------------------------------------------------------------------------
*/

require open Stdlib.Disj;

/******************************************************************************
*  Deletion of ⊥ 
******************************************************************************/

// Prelim 

symbol insertBot : 𝕃 o → ℕ → 𝕃 o;
rule insertBot □ 0 ↪ (⊥ ⸬ □)
with insertBot □ (_ +1) ↪ □
with insertBot ($l0 ⸬ $l) 0 ↪ (⊥ ⸬ ($l0 ⸬ $l))
with insertBot ($l0 ⸬ $l) ($n +1) ↪ $l0 ⸬ (insertBot $l $n);

symbol insertBots : 𝕃 o → 𝕃 nat → 𝕃 o;
rule insertBots $l □ ↪ $l
with insertBots $l ($n ⸬ $nl) ↪ insertBots (insertBot $l $n) $nl;

// Theorems

opaque symbol deleteBot (n : ℕ) (c: 𝕃 o) :
π (disj (insertBot c n) = disj c)≔
begin
    induction
        {induction
            {reflexivity}
            {assume x xlist h0; 
            simplify; 
            rewrite disj_correct; 
            rewrite ⊥∨; 
            reflexivity}} 
        {assume n h0; 
        induction
            {reflexivity}
            {assume x c;
            simplify;
            assume h1;
            rewrite disj_correct;
            rewrite disj_correct;
            rewrite (h0 c);
            reflexivity}}
end;

opaque symbol deleteBots (n : 𝕃 nat) (c: 𝕃 o):
π (disj (insertBots c n) = disj c)≔
begin
    induction
        {induction
            {reflexivity}
            {assume x xlist h0; 
            reflexivity}}
        {induction
            {assume n h0 c; 
            simplify; 
            rewrite left deleteBot 0 c; 
            rewrite left h0 (insertBot c 0); 
            reflexivity}
            {assume n h0 nlist h1 c; 
            rewrite left (deleteBot (n +1) c); 
            rewrite left h1 (insertBot c (n +1)); 
            reflexivity;}}
end;

// Application Example

assert a b c ⊢ deleteBots (0 ⸬ 3 ⸬ □) (a ⸬ b ⸬ c ⸬ □) : 
    π ((⊥ ∨ a ∨ b ∨ ⊥ ∨ c) = (a ∨ b ∨ c));

/******************************************************************************
*  N-ary Transform Theorem
******************************************************************************/

// Theorem

opaque symbol transform_n [l : τ o] (c0 c1 c2: 𝕃 o): 
π (l ⇒ disj c1) → π (disj (c0 ++ (l ⸬ c2))) → π (disj (c0 ++ c1 ++ c2)) ≔
begin
    assume l c0 c1 c2 h2 h3;
    rewrite disj_++_correct;
    have H0: π ((disj c0) ∨ disj (l ⸬ c2))
        {rewrite left disj_++_correct; refine h3};
    refine ∨ₑ H0 _ _
        {assume h4; refine ∨ᵢ₁ h4}
        {assume h4;
         have H1: π (l ∨ disj c2)
            {rewrite left disj_correct; refine h4};
        rewrite disj_++_correct;
        refine ∨ₑ H1 _ _
            {assume h5;
            refine ∨ᵢ₂ (∨ᵢ₁ (h2 h5))}
            {assume h5;
            refine ∨ᵢ₂ (∨ᵢ₂ h5)}}
end;

// Application Example

assert l0 l1 l2 l3 l1' l1'' ⊢ transform_n [l1] (l0 ⸬ □) (l1' ⸬ l1'' ⸬ □) (l2 ⸬ l3 ⸬ □): 
    (π (l1 ⇒ (l1' ∨ l1''))) →  π (l0 ∨ l1 ∨ l2 ∨ l3) → π (l0 ∨ l1' ∨ l1'' ∨ l2 ∨ l3);

/******************************************************************************
*  Lifting through a Binary Connective
******************************************************************************/

opaque symbol mapAndLeft [a p q : Prop] : (π p → π q) → π (p ∧ a) → π (q ∧ a) ≔
begin
  assume a p q f h;
  refine ∧ᵢ (f (∧ₑ₁ h)) (∧ₑ₂ h);
end;

opaque symbol mapAndRight [a p q : Prop] : (π p → π q) → π (a ∧ p) → π (a ∧ q) ≔
begin
  assume a p q f h;
  refine ∧ᵢ (∧ₑ₁ h) (f (∧ₑ₂ h));
end;

opaque symbol mapOrLeft [a p q : Prop] : (π p → π q) → π (p ∨ a) → π (q ∨ a) ≔
begin
  assume a p q f h;
  refine ∨ₑ h (λ hp, ∨ᵢ₁ (f hp)) (λ ha, ∨ᵢ₂ ha);
end;

opaque symbol mapOrRight [a p q : Prop] : (π p → π q) → π (a ∨ p) → π (a ∨ q) ≔
begin
  assume a p q f h;
  refine ∨ₑ h (λ ha, ∨ᵢ₁ ha) (λ hp, ∨ᵢ₂ (f hp));
end;
