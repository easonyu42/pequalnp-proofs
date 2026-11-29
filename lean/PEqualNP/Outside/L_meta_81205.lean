import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_81205 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7829899986 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [16, 15]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 17]⟩, ⟨.and, [20, 18]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [19, 22]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [21, 23]⟩, ⟨.or, [24, 25]⟩], 26⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
