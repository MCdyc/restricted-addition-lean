import RestrictedAddition.PairUnion

namespace RA.Pair

/-- Each exceptional row can use at most r slots from earlier blocks.
The two actual charges need not be equal. -/
theorem pair_offset {es : History} {L : List Nat} {a b t r da db : Nat} {P Q U E D : Pred}
    (c : Cut es L a b P Q U E D) (k : Nat)
    (ha : num L (Knows es a) + k + da ≤ t + r)
    (hb : num L (Knows es b) + edge es a b + db ≤ t + r)
    (da' : da ≤ r) (db' : db ≤ r) :
    num L (Parents es a) + num L (Parents es b) + edge es a b + da + db ≤
      min (num L (Y P U)) (t - 1 - num L (Ext L es (Y P U))) +
      min (num L (Z P Q U)) (t - k - num L (Ext L es (Z P Q U))) + 1 + r + r := by
  have h := pair_count_slots c (List.Subset.refl L)
  have he : edge es a b ≤ 1 := by unfold edge; split <;> omega
  omega

end RA.Pair
