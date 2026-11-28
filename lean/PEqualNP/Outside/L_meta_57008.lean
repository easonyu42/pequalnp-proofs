import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57008 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180925 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [4, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [1]⟩, ⟨.and, [0, 12]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
