import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57131 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182331 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [16, 15]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
