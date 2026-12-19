/* 
---------------------------------------------------------------------------
Library on User-Defined Tactics for Leo-III Verification
---------------------------------------------------------------------------

This file defines user-defined tactics used in the verification of
Leo-III proofs within Lambdapi. It introduces the abstract `Tactic`
type together with basic tactic combinators and derived strategies
for clausification steps, including:

  • Term simplification
  • Boolean transformations during clausification
  • Literal Normalization
---------------------------------------------------------------------------
*/

require open Stdlib.HOL Stdlib.Impred Stdlib.List Stdlib.String Stdlib.Univ Stdlib.Tactic Leo-III-lambdapi-lib.CNFeq Leo-III-lambdapi-lib.TptpArithmatic;

/******************************************************************************
 *  Setup for the user defined tactic         
 ******************************************************************************/

 symbol tactic : Set;
 rule τ tactic ↪ Tactic;

 notation #orelse infix left 10000;
 symbol #and ≔ &;
 
 symbol set0 : Set;
 rule τ set0 ↪ Set; 

 // needed for tactic terms over polymorphic proof-producing lemmas

 unif_rule @η $l $a ≡ Π x:$b, π $c.[x] ↪ [$l ≡ prop; $a ≡ `∀ x:$b, $c.[x]];
 unif_rule @η $l $a ≡ Π x:$b, @η prop $c.[x] ↪ [$l ≡ prop; $a ≡ `∀ x:$b, $c.[x]];

/******************************************************************************
 *  Tactic for Leo-III term simplification        
 ******************************************************************************/
  
symbol applyAny : 𝕃 tactic → Tactic;
 rule applyAny ($t0 ⸬ ($t1 ⸬ $tl)) ↪ $t0 #orelse (applyAny ($t1 ⸬ $tl))
 with applyAny ($t0 ⸬ □) ↪ $t0;
 
 symbol listOfAllSimpRules ≔ ((#rewrite "" "" ∨_idem) ⸬ (#rewrite "" "" em_eq_l) ⸬ (#rewrite "" "" em_eq_r) ⸬ (#rewrite "" "" ∨⊤) ⸬ 
     (#rewrite "" "" ⊤∨) ⸬ (#rewrite "" "" ∨⊥) ⸬ (#rewrite "" "" ⊥∨) ⸬ (#rewrite "" "" ∧_idem) ⸬ (#rewrite "" "" ∧_contra_r) ⸬ (#rewrite "" "" ∧_contra_l) ⸬ 
     (#rewrite "" "" ∧⊤) ⸬ (#rewrite "" "" ⊤∧) ⸬ (#rewrite "" "" ∧⊥) ⸬ (#rewrite "" "" ⊥∧) ⸬ (#rewrite "" "" ⇒⊤) ⸬ (#rewrite "" "" ⊥⇒) ⸬ (#rewrite "" "" ⊤⇒) ⸬ 
     (#rewrite "" "" ⇒⊥) ⸬ (#rewrite "" "" ⇒_refl) ⸬ (#rewrite "" "" ⇔⊤) ⸬ (#rewrite "" "" ⊤⇔) ⸬ (#rewrite "" "" ⊥⇔) ⸬ (#rewrite "" "" ⇔⊥) ⸬ 
     (#rewrite "" "" ⇔_refl) ⸬ (#rewrite "" "" ¬⊤) ⸬ (#rewrite "" "" ¬⊥) ⸬ (#rewrite "" "" ¬¬ₑ_eq) ⸬ (#rewrite "" "" =⊤) ⸬ (#rewrite "" "" ⊤=) ⸬ 
     (#rewrite "" "" =⊥) ⸬ (#rewrite "" "" ⊥=) ⸬ (#rewrite "" "" [prop] refl=⊤) ⸬ (#rewrite "" "" ≠⊥) ⸬ (#rewrite "" "" ⊥≠) ⸬ (#rewrite "" "" ≠⊤) ⸬ 
     (#rewrite "" "" ⊤≠) ⸬ (#rewrite "" "" [prop] ¬refl=⊥) ⸬ (#rewrite "" "" [prop] ∀_const) ⸬ (#rewrite "" "" [prop] ∃_const) ⸬ (#rewrite "" "" ¬x=_idem) ⸬ (#rewrite "" "" =¬x_idem) ⸬ 
     (#rewrite "" "" [prop] polarity_switch) ⸬ (#refine "⊤ᵢ") ⸬ □);
     // the rules and ... are added as Leo omits trivially false literals, we account for this using this rule

 // The caller handles identity closure after beta/eta normalization. Refining
 // with a lambda earlier can leave typing constraints on a quantified goal.
 symbol applyAllSimplificationsOnce ≔ applyAny listOfAllSimpRules #orelse #simplify_beta;

 // version of the tactic also applying the arithmatic rules

 symbol listOfAllArithRules ≔ ((#rewrite "" "" [prop] (tptp_difference_simp [tptp_int])) ⸬ (#rewrite "" "" [prop] (tptp_lesseq_simp [tptp_int])) ⸬ 
      (#rewrite "" "" [prop] (tptp_greater_simp [tptp_int])) ⸬ (#rewrite "" "" [prop] (tptp_greatereq_simp [tptp_int])) ⸬

      (#rewrite "" "" [prop] (tptp_difference_simp [tptp_rat])) ⸬ (#rewrite "" "" [prop] (tptp_lesseq_simp [tptp_rat])) ⸬ 
      (#rewrite "" "" [prop] (tptp_greater_simp [tptp_rat])) ⸬ (#rewrite "" "" [prop] (tptp_greatereq_simp [tptp_rat])) ⸬

      (#rewrite "" "" [prop] (tptp_difference_simp [tptp_real])) ⸬ (#rewrite "" "" [prop] (tptp_lesseq_simp [tptp_real])) ⸬ 
      (#rewrite "" "" [prop] (tptp_greater_simp [tptp_real])) ⸬ (#rewrite "" "" [prop] (tptp_greatereq_simp [tptp_real])) ⸬ □);

 // The arithmetic variant likewise leaves identity closure to the caller.
 symbol applyAllSimplificationsWithArithmaticOnce ≔ (applyAny listOfAllSimpRules #orelse applyAny listOfAllArithRules #orelse #simplify_beta);

/******************************************************************************
*  Definition of Leo-III literal normalization
******************************************************************************/

symbol applyAnyAtPos : String → 𝕃 (string ⤳ tactic) → Tactic;
rule applyAnyAtPos $pat ($t0 ⸬ ($t1 ⸬ $tl)) ↪ ($t0 $pat) #orelse (applyAnyAtPos $pat ($t1 ⸬ $tl))
with applyAnyAtPos $pat ($t0 ⸬ □) ↪ $t0 $pat;

symbol LitNormRules ≔ 
    (λ pat: String, (#rewrite "" pat =⊤)) ⸬ (λ pat: String, (#rewrite "" pat ⊤=)) ⸬ 
    (λ pat: String, (#rewrite "" pat =⊥)) ⸬ (λ pat: String, (#rewrite "" pat ⊥=)) ⸬
    (λ pat: String, (#rewrite "" pat [prop] polarity_switch)) ⸬ (λ pat: String, (#rewrite "" pat [prop] refl=⊤)) ⸬ □;

symbol normalizeTerms ≔ #and (#and (#repeat (#rewrite "" "" ¬⊥)) (#repeat (#rewrite "" "" ¬⊤))) (#repeat (#rewrite "" "" ¬¬ₑ_eq));

symbol normalizeEqLit ≔ 
#and
  normalizeTerms
  (#and
    (#and 
      (#and ((#repeat (applyAnyAtPos ".[x in x = _]" LitNormRules)))
            (#repeat (applyAnyAtPos ".[x in _ = x]" LitNormRules)))
      (#and ((#repeat (applyAnyAtPos ".[x in ¬ x = _]" LitNormRules)))
            (#repeat (applyAnyAtPos ".[x in _ = ¬ x]" LitNormRules))))
    normalizeTerms)
;

symbol close= ≔ (#and (#rewrite "" ".[x in x]" (refl=⊤ o)) (#refine "⊤ᵢ"));

symbol closeEq (t: Set) ≔
(close= #orelse (#and (#rewrite "" ".[x in x = _]" [prop] (=_sym [t])) close=) #orelse (#and (#rewrite "" ".[x in ¬ x = _]" [prop] (=_sym [t])) close=));

/******************************************************************************
*  Definition of Leo-III clausification tactic        
******************************************************************************/

// Boolean identities

symbol normAsso ≔ #repeat ((#rewrite "" "" [prop] ∧_assoc) #orelse (#rewrite "" "" [prop] ∨_assoc));

symbol allCNFids_pattern ≔ ((λ pat: String, (#and (#rewrite "" pat [prop] deMorgan_∧) (#try #simplify_beta))) ⸬ 
                            (λ pat: String, (#and (#rewrite "" pat [prop] deMorgan_∨) (#try #simplify_beta))) ⸬ 
                            (λ pat: String, (#and (#rewrite "" pat [prop] ⇒=∨) (#try #simplify_beta))) ⸬ 
                            (λ pat: String, (#and (#rewrite "" pat [prop] ¬⇒=∧¬) (#try #simplify_beta))) ⸬ 
                            (λ pat: String, (#and (#and (#rewrite "" pat [prop] ∧∨_dist_l) normAsso) (#try #simplify_beta))) ⸬ 
                            (λ pat: String, (#and (#and (#rewrite "" pat [prop] ∧∨_dist_r) normAsso) (#try #simplify_beta))) ⸬ 
                            (λ pat: String, (#and (#rewrite "" pat ¬¬ₑ_eq) (#try #simplify_beta))) ⸬ 
                            (λ pat: String, (#and (#rewrite "" pat [prop] ∨_assoc) (#try #simplify_beta))) ⸬ 
                            (λ pat: String, (#and (#rewrite "" pat [prop] ∧_assoc) (#try #simplify_beta))) ⸬ □);

symbol boolIds_pattern (pattern: String) ≔ (applyAnyAtPos pattern allCNFids_pattern);

/******************************************************************************
 *  Implicit Transformations         
 ******************************************************************************/

// Identification of trivially false literals with ⊥
symbol removeTrivialFalse (pattern: String) ≔ #try ((#rewrite "" pattern [prop] ¬refl=⊥) #orelse (#rewrite "" pattern ¬⊤));
