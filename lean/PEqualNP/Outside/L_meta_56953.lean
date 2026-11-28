import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56953 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180769 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 0]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [13, 12]⟩, ⟨.not, [15]⟩, ⟨.and, [14, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
