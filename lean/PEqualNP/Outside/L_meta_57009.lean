import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57009 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181032 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [11]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
