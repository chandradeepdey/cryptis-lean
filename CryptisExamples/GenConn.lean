module

public import CryptisExamples.GenConn.Impl
public import CryptisExamples.GenConn.Proofs

/-! The generic reliable connection case study (`GenConn`).

Built on top of ISO-DH, `GenConn` provides ordered, authenticated, bidirectional channels
parameterized by a channel invariant over in-flight message lists and an initialization predicate
for each role. -/
