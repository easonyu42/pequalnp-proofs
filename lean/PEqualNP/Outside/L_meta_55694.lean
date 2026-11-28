import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55694 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491327 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [14, 12]⟩, ⟨.or, [15, 0]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
