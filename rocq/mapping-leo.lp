// Leo-specific computational mappings.
builtin "Leo.mapping.lp_insertBot" ≔ MetaTheorems.insertBot;
builtin "Leo.mapping.lp_insertBots" ≔ MetaTheorems.insertBots;

// Parse the original bridge arguments through the native Rocq reifier.
builtin "lp_bool_bridge" ≔ CNF.bool_bridge;

// Computational primitives only. Correctness theorem names must remain
// unmapped so that their existing Lambdapi proof terms are exported.
builtin "Leo.CNFComputations.nnf_prop" ≔ CNFCore.nnf_prop;
builtin "Leo.CNFComputations.nnf_Other" ≔ CNFCore.nnf_Other;
builtin "Leo.CNFComputations.nnf_Neg" ≔ CNFCore.nnf_Neg;
builtin "Leo.CNFComputations.nnf_And" ≔ CNFCore.nnf_And;
builtin "Leo.CNFComputations.nnf_OR" ≔ CNFCore.nnf_OR;
builtin "Leo.CNFComputations.nnf_Impl" ≔ CNFCore.nnf_Impl;
builtin "Leo.CNFComputations.nnf_prop_ind" ≔ CNFCore.ind_nnf_prop;
builtin "Leo.CNFComputations.nnf_propS" ≔ CNFCore.nnf_propS;
builtin "Leo.CNFComputations.nnf_denote" ≔ CNFCore.nnf_denote;

builtin "Leo.CNFComputations.nnf_polarity" ≔ CNFCore.nnf_polarity;
builtin "Leo.CNFComputations.nnf_positive" ≔ CNFCore.nnf_positive;
builtin "Leo.CNFComputations.nnf_negative" ≔ CNFCore.nnf_negative;
builtin "Leo.CNFComputations.nnf_polarity_ind" ≔ CNFCore.ind_nnf_polarity;
builtin "Leo.CNFComputations.nnf_polarityS" ≔ CNFCore.nnf_polarityS;
builtin "Leo.CNFComputations.nnf_flip" ≔ CNFCore.nnf_flip;
builtin "Leo.CNFComputations.nnf_with_polarity" ≔ CNFCore.nnf_with_polarity;
builtin "Leo.CNFComputations.nnf_polarity_denote" ≔ CNFCore.nnf_polarity_denote;

builtin "Leo.CNFComputations.dist_prop" ≔ CNFCore.dist_prop;
builtin "Leo.CNFComputations.dist_Other" ≔ CNFCore.dist_Other;
builtin "Leo.CNFComputations.dist_And" ≔ CNFCore.dist_And;
builtin "Leo.CNFComputations.dist_Or" ≔ CNFCore.dist_Or;
builtin "Leo.CNFComputations.dist_prop_ind" ≔ CNFCore.ind_dist_prop;
builtin "Leo.CNFComputations.dist_prop_S" ≔ CNFCore.dist_prop_S;
builtin "Leo.CNFComputations.dist_denote" ≔ CNFCore.dist_denote;
builtin "Leo.CNFComputations.nnf_to_dist" ≔ CNFCore.nnf_to_dist;
builtin "Leo.CNFComputations.prepend_each" ≔ CNFCore.prepend_each;
builtin "Leo.CNFComputations.cartesian_prepend" ≔ CNFCore.cartesian_prepend;
builtin "Leo.CNFComputations.dist_disj" ≔ CNFCore.dist_disj;
builtin "Leo.CNFComputations.dist_conj" ≔ CNFCore.dist_conj;
builtin "Leo.CNFComputations.dist" ≔ CNFCore.dist;
