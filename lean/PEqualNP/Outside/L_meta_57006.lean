import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57006 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180911 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 0]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [13]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
