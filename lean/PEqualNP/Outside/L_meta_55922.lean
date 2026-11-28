import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55922 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584243 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 11]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
