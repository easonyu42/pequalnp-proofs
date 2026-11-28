import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57130 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182325 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [12]⟩, ⟨.and, [14, 13]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [15, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
