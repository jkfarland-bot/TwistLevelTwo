module

public import TwistLevelTwo

public section

/-!
# Proved solution

Every statement of `TwistLevelTwo/Challenge.lean` is proved, with the same name and type, in the development
`TwistLevelTwo/` that this module imports: `TwistLevelTwo/Basic.lean` (powers of `i`, the fibre count over `ℂ`, the half
sum of an odd character), `TwistLevelTwo/Quartic.lean` (quartic characters), `TwistLevelTwo/OneModFour.lean` (the twist
at `p ≡ 1 (mod 4)` and the Bernoulli number of `ψχ₋₄`) and `TwistLevelTwo/ThreeModFour.lean` (the first form, the band
index over the residues and the congruence at `p ≡ 3 (mod 4)`). The definitions are those of `TwistLevelTwo/Defs.lean`,
compared by Comparator with the copies in `TwistLevelTwo/Challenge.lean` through the theorems listed in comparator.json
whose statements use them.
-/
