import ConstrainedZeta.Vol12.DriftMeshNatProof
namespace Drift

-- Exactly the same statement as the 20,480-point benchmark.
theorem original : run sample 12 = true := run_sample_all 12 (by decide +kernel)

-- The proof references a universal theorem. It does not enumerate 5 * 2^40 points.
theorem deeper : run sample 40 = true := run_sample_all 40 (by decide +kernel)

#print axioms original
#print axioms deeper
end Drift
