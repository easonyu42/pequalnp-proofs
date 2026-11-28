import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55856 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270582689 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [10, 0]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [15, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
