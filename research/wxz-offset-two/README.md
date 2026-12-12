# Denominator-offset-two lower bound

This isolates the first arithmetic case of Wang--Xie--Zhao, [Theorem 4.1](https://arxiv.org/html/2608.15681v1#S4), and counts both Farey rays around one half.

For n=4m+r, m>=1, 0<=r<=3, and a reduced left fraction x with x.den=2*x.num+2, every right fraction y with larger reduced numerator and smaller reduced denominator satisfies

`betweenCount n x y >= m+1+2*((r+1)/2)`.

The four bounds are m+1, m+3, m+3, m+5. For nonzero residue classes this is at least U(n)+1. Thus this family cannot attain the proposed exact value in those classes. This is a finite unconditional statement once the kernel and axiom audit pass; no new full formula or historical novelty is claimed.

The pack contains s/(2s+1) for m<=s<=2m-1+floor((r+1)/2), one half, and s/(2s-1) for 2m+1<=s<=2m+floor((r+1)/2). The two rays are separately injective and lie on opposite sides of one half. Reducedness rules out the raw-coordinate boundary x.num=2m. Every endpoint comparison remains strict.

Controls distinguish a real order-five interval, the strict numerator boundary (where a ray becomes the excluded endpoint), and raw coordinates (2,6) from the reduced rational representation.

Base: main at 33d5884a7b8b414bfab6d1bc5b406cf2c9741a92. Independent core uses Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Status at creation: candidate; exact-head CI required. The local workspace went offline before compilation. The new source is written independently from the mathematics and does not copy an external implementation. Solution/OffsetTwo.lean transfers the bound to the canonical definitions and receives a separate exact-head audit under the repository toolchain. Its not-minimizer theorem explicitly requires the all-residue upper bound f(n)<=U(n); that hypothesis is not smuggled in from concurrent work.

The denominator-offset-one cases, general non-half case, effective analytic tail, and finite certification remain separate. Existing upper-witness and finite-checker threads are not duplicated.
