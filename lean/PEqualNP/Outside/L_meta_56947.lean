import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56947 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180529 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [12, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [15, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
