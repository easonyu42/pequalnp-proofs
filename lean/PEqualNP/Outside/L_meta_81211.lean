import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_81211 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2016188240 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 4]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [14, 12]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [17, 11]⟩, ⟨.or, [18, 2]⟩, ⟨.or, [4, 19]⟩, ⟨.and, [15, 7]⟩, ⟨.and, [13, 10]⟩, ⟨.and, [9, 20]⟩, ⟨.or, [5, 19]⟩, ⟨.or, [22, 16]⟩, ⟨.and, [25, 24]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [23, 27]⟩], 28⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
