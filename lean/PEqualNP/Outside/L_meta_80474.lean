import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80474 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24161355183 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 9]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [17, 6]⟩, ⟨.or, [0, 17]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [18, 12]⟩, ⟨.and, [19, 16]⟩, ⟨.and, [15, 21]⟩, ⟨.or, [20, 22]⟩, ⟨.or, [23, 24]⟩], 25⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
