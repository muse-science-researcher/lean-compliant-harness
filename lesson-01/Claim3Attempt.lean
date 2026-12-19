-- Claim 3 (as stated): 「ハムレットは素晴らしい」
-- Deliberate attempt with undefined identifiers, to capture Lean's actual error.
-- autoImplicit is disabled so unknown identifiers are reported as errors
-- instead of being silently treated as implicit variables.
-- No trivializing definition (e.g. Great := fun _ => True) is introduced,
-- and no sorry is used: the statement does not even elaborate.
set_option autoImplicit false in
#check (Great Hamlet)

set_option autoImplicit false in
#check Hamlet
