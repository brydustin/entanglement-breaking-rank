theory Third_Plane_Sums
  imports Plane_Data
begin

section \<open>Sums over the third plane\<close>

subsection \<open>Contractions of (F3)--(F5)\<close>

lemma product_entry:
  "(adj (A :: complex ^ 2 ^ 'd::finite) ** B) $ \<alpha> $ \<beta> = (\<Sum>p\<in>UNIV. cnj (A $ p $ \<alpha>) * B $ p $ \<beta>)"
  by (simp add: adj_def matrix_matrix_mult_def)

text \<open>The conditions (F3)--(F5) for isometries.  They do not depend on $t$, and they are invariant under
$V_k\mapsto c_kV_kg$ with $|c_k|=1$ and $g\in U(2)$.\<close>

definition plane_frame :: "('k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite) \<Rightarrow> bool" where
  "plane_frame V \<longleftrightarrow>
     (\<forall>k. adj (V k) ** V k = mat 1) \<and>
     (\<forall>i \<beta> i' \<beta>'. (\<Sum>k\<in>UNIV. V k $ i $ \<beta> * cnj (V k $ i' $ \<beta>')) = (if i = i' \<and> \<beta> = \<beta>' then of_nat CARD('d) else 0)) \<and>
     (\<forall>i j \<beta> \<beta>' p q. (\<Sum>k\<in>UNIV. V k $ i $ \<beta> * V k $ j $ \<beta>' * cnj (minor2 (V k) p q))
        = sgn2 \<beta> \<beta>' * of_real (real CARD('d) / (real CARD('d) - 1))
          * ((if i = p \<and> j = q then 1 else 0) - (if i = q \<and> j = p then 1 else 0)))"

lemma plane_family_frame:
  assumes "plane_family t V"
  shows "plane_frame V"
proof -
  note A = assms[unfolded plane_family_def]
  show ?thesis unfolding plane_frame_def
    by (rule conjI[OF A[THEN conjunct1] A[THEN conjunct2, THEN conjunct2]])
qed

lemma plane_frameD:
  assumes "plane_frame (V :: 'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite)"
  shows "adj (V k) ** V k = mat 1"
    and "(\<Sum>k\<in>UNIV. V k $ i $ \<beta> * cnj (V k $ i' $ \<beta>')) = (if i = i' \<and> \<beta> = \<beta>' then of_nat CARD('d) else 0)"
    and "(\<Sum>k\<in>UNIV. V k $ i $ \<beta> * V k $ j $ \<beta>' * cnj (minor2 (V k) p q))
        = sgn2 \<beta> \<beta>' * of_real (real CARD('d) / (real CARD('d) - 1))
          * ((if i = p \<and> j = q then 1 else 0) - (if i = q \<and> j = p then 1 else 0))"
proof -
  note A = assms[unfolded plane_frame_def]
  show "adj (V k) ** V k = mat 1" by (rule A[THEN conjunct1, rule_format])
  show "(\<Sum>k\<in>UNIV. V k $ i $ \<beta> * cnj (V k $ i' $ \<beta>')) = (if i = i' \<and> \<beta> = \<beta>' then of_nat CARD('d) else 0)"
    by (rule A[THEN conjunct2, THEN conjunct1, THEN spec, THEN spec, THEN spec, THEN spec])
  show "(\<Sum>k\<in>UNIV. V k $ i $ \<beta> * V k $ j $ \<beta>' * cnj (minor2 (V k) p q))
        = sgn2 \<beta> \<beta>' * of_real (real CARD('d) / (real CARD('d) - 1))
          * ((if i = p \<and> j = q then 1 else 0) - (if i = q \<and> j = p then 1 else 0))"
    by (rule A[THEN conjunct2, THEN conjunct2, THEN spec, THEN spec, THEN spec, THEN spec, THEN spec, THEN spec])
qed

lemma contraction_two:
  assumes F: "plane_frame (V :: 'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite)"
  shows "(\<Sum>k\<in>UNIV. (adj (A :: complex ^ 2 ^ 'd) ** V k) $ \<alpha> $ \<beta> * cnj ((adj (B :: complex ^ 2 ^ 'd) ** V k) $ \<alpha>' $ \<beta>'))
      = (if \<beta> = \<beta>' then of_nat CARD('d) * (adj A ** B) $ \<alpha> $ \<alpha>' else 0)"
proof -
  have "(\<Sum>k\<in>UNIV. (adj A ** V k) $ \<alpha> $ \<beta> * cnj ((adj B ** V k) $ \<alpha>' $ \<beta>'))
      = (\<Sum>k\<in>UNIV. \<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. (cnj (A $ p $ \<alpha>) * B $ q $ \<alpha>') * (V k $ p $ \<beta> * cnj (V k $ q $ \<beta>')))"
    unfolding product_entry cnj_sum complex_cnj_mult complex_cnj_cnj sum_product by (simp only: mult_ac)
  also have "\<dots> = (\<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. (cnj (A $ p $ \<alpha>) * B $ q $ \<alpha>') * (\<Sum>k\<in>UNIV. V k $ p $ \<beta> * cnj (V k $ q $ \<beta>')))"
    unfolding sum_distrib_left by (rule sum_rotate)
  also have "\<dots> = (if \<beta> = \<beta>' then of_nat CARD('d) * (adj A ** B) $ \<alpha> $ \<alpha>' else 0)"
    unfolding plane_frameD(2)[OF F] product_entry sum_distrib_left by (simp add: if_distrib mult_ac cong: if_cong)
  finally show ?thesis .
qed

lemma antisymmetric_delta:
  fixes f g h l :: "'d \<Rightarrow> complex"
  shows "f (fst r) * g (snd r) * (h (fst u) * l (snd u))
      * (w * ((if fst r = fst u \<and> snd r = snd u then 1 else 0) - (if fst r = snd u \<and> snd r = fst u then 1 else 0)))
    = (if u = r then w * ((f (fst r) * h (fst r)) * (g (snd r) * l (snd r))) else 0)
      - (if u = (snd r, fst r) then w * ((f (fst r) * l (fst r)) * (g (snd r) * h (snd r))) else 0)"
proof -
  have 1: "f (fst r) * g (snd r) * (h (fst u) * l (snd u)) * (w * (if fst r = fst u \<and> snd r = snd u then 1 else 0))
      = (if u = r then w * ((f (fst r) * h (fst r)) * (g (snd r) * l (snd r))) else 0)"
  proof (cases "u = r")
    case True
    show ?thesis unfolding True by (simp add: mult_ac)
  next
    case False
    hence "\<not> (fst r = fst u \<and> snd r = snd u)" by (metis prod_eqI)
    thus ?thesis using False by (simp only: if_False mult_zero_right)
  qed
  have 2: "f (fst r) * g (snd r) * (h (fst u) * l (snd u)) * (w * (if fst r = snd u \<and> snd r = fst u then 1 else 0))
      = (if u = (snd r, fst r) then w * ((f (fst r) * l (fst r)) * (g (snd r) * h (snd r))) else 0)"
  proof (cases "u = (snd r, fst r)")
    case True
    show ?thesis unfolding True by (simp add: mult_ac)
  next
    case False
    hence "\<not> (fst r = snd u \<and> snd r = fst u)" by (metis prod.collapse)
    thus ?thesis using False by (simp only: if_False mult_zero_right)
  qed
  show ?thesis unfolding right_diff_distrib 1 2 ..
qed

lemma contraction_four:
  fixes A B C D :: "complex ^ 2 ^ 'd::finite"
  assumes F: "plane_frame (V :: 'k::finite \<Rightarrow> complex ^ 2 ^ 'd)"
  shows "(\<Sum>k\<in>UNIV. (adj A ** V k) $ \<alpha> $ \<beta> * (adj B ** V k) $ \<alpha>' $ \<beta>'
        * cnj ((adj C ** V k) $ \<gamma> $ 1 * (adj D ** V k) $ \<gamma>' $ 2 - (adj C ** V k) $ \<gamma> $ 2 * (adj D ** V k) $ \<gamma>' $ 1))
      = sgn2 \<beta> \<beta>' * of_real (real CARD('d) / (real CARD('d) - 1))
        * ((adj A ** C) $ \<alpha> $ \<gamma> * (adj B ** D) $ \<alpha>' $ \<gamma>' - (adj A ** D) $ \<alpha> $ \<gamma>' * (adj B ** C) $ \<alpha>' $ \<gamma>)"
proof -
  let ?c = "of_real (real CARD('d) / (real CARD('d) - 1)) :: complex"
  have M: "(adj C ** V k) $ \<gamma> $ 1 * (adj D ** V k) $ \<gamma>' $ 2 - (adj C ** V k) $ \<gamma> $ 2 * (adj D ** V k) $ \<gamma>' $ 1
      = (\<Sum>r\<in>UNIV. cnj (C $ fst r $ \<gamma>) * cnj (D $ snd r $ \<gamma>') * minor2 (V k) (fst r) (snd r))" for k
    unfolding product_entry sum_product sum_pair fst_conv snd_conv sum_subtractf[symmetric] minor2_def
    by (intro sum.cong refl) (simp add: right_diff_distrib mult_ac)
  have L: "(adj A ** V k) $ \<alpha> $ \<beta> * (adj B ** V k) $ \<alpha>' $ \<beta>'
      = (\<Sum>r\<in>UNIV. cnj (A $ fst r $ \<alpha>) * cnj (B $ snd r $ \<alpha>') * (V k $ fst r $ \<beta> * V k $ snd r $ \<beta>'))" for k
    unfolding product_entry sum_product sum_pair fst_conv snd_conv by (simp only: mult_ac)
  have "(\<Sum>k\<in>UNIV. (adj A ** V k) $ \<alpha> $ \<beta> * (adj B ** V k) $ \<alpha>' $ \<beta>'
        * cnj ((adj C ** V k) $ \<gamma> $ 1 * (adj D ** V k) $ \<gamma>' $ 2 - (adj C ** V k) $ \<gamma> $ 2 * (adj D ** V k) $ \<gamma>' $ 1))
      = (\<Sum>k\<in>UNIV. \<Sum>r\<in>UNIV. \<Sum>u\<in>UNIV. (cnj (A $ fst r $ \<alpha>) * cnj (B $ snd r $ \<alpha>') * (C $ fst u $ \<gamma> * D $ snd u $ \<gamma>'))
          * (V k $ fst r $ \<beta> * V k $ snd r $ \<beta>' * cnj (minor2 (V k) (fst u) (snd u))))"
    unfolding M L cnj_sum complex_cnj_mult complex_cnj_cnj sum_product by (simp only: mult_ac)
  also have "\<dots> = (\<Sum>r\<in>UNIV. \<Sum>u\<in>UNIV. (cnj (A $ fst r $ \<alpha>) * cnj (B $ snd r $ \<alpha>') * (C $ fst u $ \<gamma> * D $ snd u $ \<gamma>'))
          * (\<Sum>k\<in>UNIV. V k $ fst r $ \<beta> * V k $ snd r $ \<beta>' * cnj (minor2 (V k) (fst u) (snd u))))"
    unfolding sum_distrib_left by (rule sum_rotate)
  also have "\<dots> = (\<Sum>r\<in>UNIV. \<Sum>u\<in>UNIV. (if u = r then sgn2 \<beta> \<beta>' * ?c * ((cnj (A $ fst r $ \<alpha>) * C $ fst r $ \<gamma>) * (cnj (B $ snd r $ \<alpha>') * D $ snd r $ \<gamma>')) else 0)
        - (if u = (snd r, fst r) then sgn2 \<beta> \<beta>' * ?c * ((cnj (A $ fst r $ \<alpha>) * D $ fst r $ \<gamma>') * (cnj (B $ snd r $ \<alpha>') * C $ snd r $ \<gamma>)) else 0))"
    unfolding plane_frameD(3)[OF F]
    by (intro sum.cong refl) (rule antisymmetric_delta)
  also have "\<dots> = sgn2 \<beta> \<beta>' * ?c * ((adj A ** C) $ \<alpha> $ \<gamma> * (adj B ** D) $ \<alpha>' $ \<gamma>' - (adj A ** D) $ \<alpha> $ \<gamma>' * (adj B ** C) $ \<alpha>' $ \<gamma>)"
    unfolding sum_subtractf product_entry sum_product right_diff_distrib
    by (simp only: sum.delta finite UNIV_I if_True) (simp only: sum_pair fst_conv snd_conv sum_distrib_left)
  finally show ?thesis .
qed

subsection \<open>Splitting off the two fixed planes\<close>

lemma sum_split_two:
  fixes f :: "'k::finite \<Rightarrow> complex"
  assumes "i \<noteq> j"
  shows "(\<Sum>k\<in>UNIV. f k) = f i + f j + (\<Sum>k\<in>UNIV - {i, j}. f k)"
proof -
  have "(\<Sum>k\<in>UNIV. f k) = f i + (\<Sum>k\<in>UNIV - {i}. f k)" by (simp add: sum.remove)
  also have "(\<Sum>k\<in>UNIV - {i}. f k) = f j + (\<Sum>k\<in>UNIV - {i} - {j}. f k)" using assms by (simp add: sum.remove)
  also have "UNIV - {i} - {j} = UNIV - {i, j}" by auto
  finally show ?thesis by (simp add: add.assoc)
qed

text \<open>In the following four identities $i\ne j$ are fixed.  The sums run over the planes $k\ne i,j$,
and $\Psi_k$ is the phase of the triple $(i,j,k)$.\<close>

lemma third_sums:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes F: "plane_frame V" and D: "plane_data V e s n" and d: "CARD('d) = 4" and ij: "i \<noteq> j"
  defines "Z2 \<equiv> \<lambda>k. pauli_mat (s k i) (n k i)" and "Z1 \<equiv> \<lambda>k. pauli_mat (s j k) (n j k)" and "Z3 \<equiv> pauli_mat (s i j) (n i j)"
    and "\<psi> \<equiv> \<lambda>k. tri_phase e i j k" and "K \<equiv> UNIV - {i, j}"
    and "\<delta> \<equiv> \<lambda>\<alpha> \<beta> :: 2. if \<alpha> = \<beta> then 1 else 0 :: complex"
  shows "(\<Sum>k\<in>K. Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<beta>' $ \<alpha>') = 4 * \<delta> \<beta> \<beta>' * \<delta> \<alpha> \<alpha>' - \<delta> \<alpha> \<beta> * \<delta> \<alpha>' \<beta>' - Z3 $ \<alpha> $ \<beta> * Z3 $ \<beta>' $ \<alpha>'"
    and "(\<Sum>k\<in>K. cnj (\<psi> k) * (Z2 k $ \<alpha> $ \<beta> * Z1 k $ \<beta>' $ \<alpha>')) = 4 * \<delta> \<beta> \<beta>' * Z3 $ \<alpha> $ \<alpha>' - \<delta> \<alpha> \<beta> * Z3 $ \<beta>' $ \<alpha>' - \<delta> \<alpha>' \<beta>' * Z3 $ \<alpha> $ \<beta>"
proof -
  note Dij = plane_dataD[OF D ij] and Dji = plane_dataD[OF D ij[symmetric]]
  have iso: "(adj (V k) ** V k) $ \<alpha> $ \<beta> = \<delta> \<alpha> \<beta>" for k \<alpha> \<beta>
    unfolding plane_frameD(1)[OF F] by (simp add: mat_def \<delta>_def)
  have u: "e a b * cnj (e a b) = 1" if "a \<noteq> b" for a b
    using plane_dataD(1)[OF D that] by (simp only: complex_norm_square[symmetric]) simp
  have ik: "(adj (V i) ** V k) $ \<alpha> $ \<beta> = cnj (e k i) * Z2 k $ \<alpha> $ \<beta>" if "k \<noteq> i" for k \<alpha> \<beta>
    unfolding plane_dataD(6)[OF D that[symmetric]] Z2_def using plane_dataD(2,3,4)[OF D that] by simp
  have jk: "(adj (V j) ** V k) $ \<alpha> $ \<beta> = e j k * Z1 k $ \<alpha> $ \<beta>" if "k \<noteq> j" for k \<alpha> \<beta>
    unfolding plane_dataD(6)[OF D that[symmetric]] Z1_def ..
  have c: "cnj (Z1 k $ \<alpha> $ \<beta>) = Z1 k $ \<beta> $ \<alpha>" "cnj (Z2 k $ \<alpha> $ \<beta>) = Z2 k $ \<beta> $ \<alpha>" "cnj (Z3 $ \<alpha> $ \<beta>) = Z3 $ \<beta> $ \<alpha>" for k \<alpha> \<beta>
    by (simp_all add: Z1_def Z2_def Z3_def pauli_mat_cnj)
  have ij': "(adj (V i) ** V j) $ \<alpha> $ \<beta> = e i j * Z3 $ \<alpha> $ \<beta>" for \<alpha> \<beta> unfolding Dij(6) Z3_def ..
  have ji': "(adj (V j) ** V i) $ \<alpha> $ \<beta> = cnj (e i j) * Z3 $ \<alpha> $ \<beta>" for \<alpha> \<beta>
    unfolding Dji(6) Z3_def Dij(2,3,4) ..
  have \<delta>c: "cnj (\<delta> \<alpha> \<beta>) = \<delta> \<alpha> \<beta>" for \<alpha> \<beta> by (simp add: \<delta>_def)
  show "(\<Sum>k\<in>K. Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<beta>' $ \<alpha>') = 4 * \<delta> \<beta> \<beta>' * \<delta> \<alpha> \<alpha>' - \<delta> \<alpha> \<beta> * \<delta> \<alpha>' \<beta>' - Z3 $ \<alpha> $ \<beta> * Z3 $ \<beta>' $ \<alpha>'"
  proof -
    have "(\<Sum>k\<in>K. (adj (V i) ** V k) $ \<alpha> $ \<beta> * cnj ((adj (V i) ** V k) $ \<alpha>' $ \<beta>')) = (\<Sum>k\<in>K. Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<beta>' $ \<alpha>')"
    proof (rule sum.cong[OF refl])
      fix k assume "k \<in> K" hence k: "k \<noteq> i" by (simp add: K_def)
      have "(adj (V i) ** V k) $ \<alpha> $ \<beta> * cnj ((adj (V i) ** V k) $ \<alpha>' $ \<beta>') = (e k i * cnj (e k i)) * (Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<beta>' $ \<alpha>')"
        unfolding ik[OF k] complex_cnj_mult complex_cnj_cnj c by (simp only: mult_ac)
      thus "(adj (V i) ** V k) $ \<alpha> $ \<beta> * cnj ((adj (V i) ** V k) $ \<alpha>' $ \<beta>') = Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<beta>' $ \<alpha>'"
        unfolding u[OF k] by simp
    qed
    moreover have "(adj (V i) ** V j) $ \<alpha> $ \<beta> * cnj ((adj (V i) ** V j) $ \<alpha>' $ \<beta>') = Z3 $ \<alpha> $ \<beta> * Z3 $ \<beta>' $ \<alpha>'"
    proof -
      have "(adj (V i) ** V j) $ \<alpha> $ \<beta> * cnj ((adj (V i) ** V j) $ \<alpha>' $ \<beta>') = (e i j * cnj (e i j)) * (Z3 $ \<alpha> $ \<beta> * Z3 $ \<beta>' $ \<alpha>')"
        unfolding ij' complex_cnj_mult c by (simp only: mult_ac)
      thus ?thesis unfolding u[OF ij] by simp
    qed
    moreover note contraction_two[OF F, of "V i" \<alpha> \<beta> "V i" \<alpha>' \<beta>', unfolded sum_split_two[OF ij] iso, folded K_def]
    ultimately show ?thesis unfolding \<delta>c d by (simp add: \<delta>_def algebra_simps)
  qed
  show "(\<Sum>k\<in>K. cnj (\<psi> k) * (Z2 k $ \<alpha> $ \<beta> * Z1 k $ \<beta>' $ \<alpha>')) = 4 * \<delta> \<beta> \<beta>' * Z3 $ \<alpha> $ \<alpha>' - \<delta> \<alpha> \<beta> * Z3 $ \<beta>' $ \<alpha>' - \<delta> \<alpha>' \<beta>' * Z3 $ \<alpha> $ \<beta>"
  proof -
    have "(\<Sum>k\<in>K. (adj (V i) ** V k) $ \<alpha> $ \<beta> * cnj ((adj (V j) ** V k) $ \<alpha>' $ \<beta>')) = (\<Sum>k\<in>K. e i j * (cnj (\<psi> k) * (Z2 k $ \<alpha> $ \<beta> * Z1 k $ \<beta>' $ \<alpha>')))"
    proof (rule sum.cong[OF refl])
      fix k assume "k \<in> K" hence k: "k \<noteq> i" "k \<noteq> j" by (simp_all add: K_def)
      have "e i j * cnj (\<psi> k) = (e i j * cnj (e i j)) * (cnj (e k i) * cnj (e j k))"
        unfolding \<psi>_def tri_phase_def complex_cnj_mult by (simp only: mult_ac)
      hence "e i j * cnj (\<psi> k) = cnj (e k i) * cnj (e j k)" unfolding u[OF ij] by simp
      thus "(adj (V i) ** V k) $ \<alpha> $ \<beta> * cnj ((adj (V j) ** V k) $ \<alpha>' $ \<beta>') = e i j * (cnj (\<psi> k) * (Z2 k $ \<alpha> $ \<beta> * Z1 k $ \<beta>' $ \<alpha>'))"
        unfolding ik[OF k(1)] jk[OF k(2)] complex_cnj_mult c mult.assoc[symmetric] by (simp only: mult_ac)
    qed
    moreover note contraction_two[OF F, of "V i" \<alpha> \<beta> "V j" \<alpha>' \<beta>', unfolded sum_split_two[OF ij] iso ij' ji' complex_cnj_mult complex_cnj_cnj c \<delta>c, folded K_def]
    ultimately have "e i j * (\<Sum>k\<in>K. cnj (\<psi> k) * (Z2 k $ \<alpha> $ \<beta> * Z1 k $ \<beta>' $ \<alpha>'))
        = e i j * (4 * \<delta> \<beta> \<beta>' * Z3 $ \<alpha> $ \<alpha>' - \<delta> \<alpha> \<beta> * Z3 $ \<beta>' $ \<alpha>' - \<delta> \<alpha>' \<beta>' * Z3 $ \<alpha> $ \<beta>)"
      unfolding sum_distrib_left[symmetric] d by (simp add: \<delta>_def algebra_simps)
    thus ?thesis by (rule mult_left_cancel[THEN iffD1, rotated]) (use u[OF ij] in auto)
  qed
qed

subsection \<open>The sums with two minors\<close>

lemma product_swapped:
  assumes D: "plane_data V e s n" and "k \<noteq> i"
  shows "(adj (V i) ** V k) $ \<alpha> $ \<beta> = cnj (e k i) * pauli_mat (s k i) (n k i) $ \<alpha> $ \<beta>"
  unfolding plane_dataD(6)[OF D assms(2)[symmetric]] using plane_dataD(2,3,4)[OF D assms(2)] by simp

lemma phase_square:
  assumes "plane_data V e s n" "j \<noteq> k"
  shows "e j k * cnj (e j k) = 1"
  using plane_dataD(1)[OF assms] by (simp only: complex_norm_square[symmetric]) simp

lemma pauli_mat_entries:
  "pauli_mat s n $ 1 $ 1 = Complex (s / 3 + n $ 3) 0" "pauli_mat s n $ 2 $ 2 = Complex (s / 3 - n $ 3) 0"
  "pauli_mat s n $ 1 $ 2 = Complex (n $ 1) (- (n $ 2))" "pauli_mat s n $ 2 $ 1 = Complex (n $ 1) (n $ 2)"
  by (simp_all add: pauli_mat_def complex_eq_iff)

lemma pauli_mat_det:
  assumes "n \<bullet> n = 1 / 3 + s\<^sup>2 / 9"
  shows "pauli_mat s n $ 1 $ 1 * pauli_mat s n $ 2 $ 2 - pauli_mat s n $ 1 $ 2 * pauli_mat s n $ 2 $ 1 = - 1 / 3"
proof -
  have "(n $ 1)\<^sup>2 + (n $ 2)\<^sup>2 + (n $ 3)\<^sup>2 = 1 / 3 + s\<^sup>2 / 9"
    using assms by (simp add: inner_vec_def sum_3 power2_eq_square)
  thus ?thesis unfolding pauli_mat_entries by (simp add: complex_eq_iff power2_eq_square algebra_simps)
qed

lemma mixed_minor:
  "pauli_mat s2 n2 $ 1 $ 1 * pauli_mat s1 n1 $ 2 $ 2 - pauli_mat s2 n2 $ 2 $ 1 * pauli_mat s1 n1 $ 1 $ 2
    - (pauli_mat s2 n2 $ 1 $ 2 * pauli_mat s1 n1 $ 2 $ 1 - pauli_mat s2 n2 $ 2 $ 2 * pauli_mat s1 n1 $ 1 $ 1)
   = of_real (- 2 / 3 * triple_m s1 s2 n1 n2)"
  unfolding pauli_mat_entries triple_m_def
  by (simp add: complex_eq_iff inner_vec_def sum_3 algebra_simps)

lemma third_sums_minors:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes F: "plane_frame V" and D: "plane_data V e s n" and d: "CARD('d) = 4" and ij: "i \<noteq> j"
  defines "Z2 \<equiv> \<lambda>k. pauli_mat (s k i) (n k i)" and "Z3 \<equiv> pauli_mat (s i j) (n i j)"
    and "\<psi> \<equiv> \<lambda>k. tri_phase e i j k" and "K \<equiv> UNIV - {i, j}"
    and "\<delta> \<equiv> \<lambda>\<alpha> \<beta> :: 2. if \<alpha> = \<beta> then 1 else 0 :: complex"
  shows "(\<Sum>k\<in>K. (cnj (\<psi> k))\<^sup>2 * (Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<alpha>' $ \<beta>'))
      = 3 * (Z3 $ \<alpha> $ \<beta> * Z3 $ \<alpha>' $ \<beta>') - \<delta> \<alpha> \<beta> * \<delta> \<alpha>' \<beta>' + 4 / 3 * sgn2 \<alpha> \<alpha>' * sgn2 \<beta> \<beta>'"
    and "(\<Sum>k\<in>K. cnj (\<psi> k) * (Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<alpha>' $ \<beta>' * of_real (tri_m s n k i j)))
      = of_real (s i j) * (\<delta> \<alpha> \<beta> * \<delta> \<alpha>' \<beta>' + Z3 $ \<alpha> $ \<beta> * Z3 $ \<alpha>' $ \<beta>')
        - 2 * sgn2 \<beta> \<beta>' * (\<delta> \<alpha> 1 * Z3 $ \<alpha>' $ 2 - Z3 $ \<alpha> $ 2 * \<delta> \<alpha>' 1 - \<delta> \<alpha> 2 * Z3 $ \<alpha>' $ 1 + Z3 $ \<alpha> $ 1 * \<delta> \<alpha>' 2)"
proof -
  define Z1 where "Z1 k = pauli_mat (s j k) (n j k)" for k
  let ?u = "e i j"
  note u = phase_square[OF D]
  have iso: "(adj (V k) ** V k) $ \<alpha> $ \<beta> = \<delta> \<alpha> \<beta>" for k \<alpha> \<beta>
    unfolding plane_frameD(1)[OF F] by (simp add: mat_def \<delta>_def)
  have ik: "(adj (V i) ** V k) $ \<alpha> $ \<beta> = cnj (e k i) * Z2 k $ \<alpha> $ \<beta>" if "k \<noteq> i" for k \<alpha> \<beta>
    unfolding product_swapped[OF D that] Z2_def ..
  have jk: "(adj (V j) ** V k) $ \<alpha> $ \<beta> = e j k * Z1 k $ \<alpha> $ \<beta>" if "k \<noteq> j" for k \<alpha> \<beta>
    unfolding plane_dataD(6)[OF D that[symmetric]] Z1_def ..
  have ij': "(adj (V i) ** V j) $ \<alpha> $ \<beta> = ?u * Z3 $ \<alpha> $ \<beta>" for \<alpha> \<beta>
    unfolding plane_dataD(6)[OF D ij] Z3_def ..
  have ji': "(adj (V j) ** V i) $ \<alpha> $ \<beta> = cnj ?u * Z3 $ \<alpha> $ \<beta>" for \<alpha> \<beta>
    unfolding product_swapped[OF D ij] Z3_def ..
  have c: "cnj (Z1 k $ \<alpha> $ \<beta>) = Z1 k $ \<beta> $ \<alpha>" "cnj (Z2 k $ \<alpha> $ \<beta>) = Z2 k $ \<beta> $ \<alpha>" "cnj (Z3 $ \<alpha> $ \<beta>) = Z3 $ \<beta> $ \<alpha>"
    "cnj (\<delta> \<alpha> \<beta>) = \<delta> \<alpha> \<beta>" for k \<alpha> \<beta>
    by (simp_all add: Z1_def Z2_def Z3_def pauli_mat_cnj \<delta>_def)
  have det3: "Z3 $ 1 $ 1 * Z3 $ 2 $ 2 - Z3 $ 1 $ 2 * Z3 $ 2 $ 1 = - 1 / 3"
    unfolding Z3_def by (rule pauli_mat_det[OF plane_dataD(5)[OF D ij]])
  have det1: "Z1 k $ 1 $ 1 * Z1 k $ 2 $ 2 - Z1 k $ 1 $ 2 * Z1 k $ 2 $ 1 = - 1 / 3" if "k \<noteq> j" for k
    unfolding Z1_def by (rule pauli_mat_det[OF plane_dataD(5)[OF D that[symmetric]]])
  have \<psi>: "?u * cnj (\<psi> k) = cnj (e k i) * cnj (e j k)" for k
  proof -
    have "?u * cnj (\<psi> k) = (?u * cnj ?u) * (cnj (e k i) * cnj (e j k))"
      unfolding \<psi>_def tri_phase_def complex_cnj_mult by (simp only: mult_ac)
    thus ?thesis unfolding u[OF ij] by simp
  qed
  have u0: "?u \<noteq> 0" using u[OF ij] by auto
  have r: "of_real (real CARD('d) / (real CARD('d) - 1)) = (4 / 3 :: complex)" by (simp add: d)
  have \<delta>1: "\<delta> 1 1 = 1" "\<delta> 2 2 = 1" "\<delta> 1 2 = 0" "\<delta> 2 1 = 0" by (simp_all add: \<delta>_def)
  show "(\<Sum>k\<in>K. (cnj (\<psi> k))\<^sup>2 * (Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<alpha>' $ \<beta>'))
      = 3 * (Z3 $ \<alpha> $ \<beta> * Z3 $ \<alpha>' $ \<beta>') - \<delta> \<alpha> \<beta> * \<delta> \<alpha>' \<beta>' + 4 / 3 * sgn2 \<alpha> \<alpha>' * sgn2 \<beta> \<beta>'"
  proof -
    define T where "T k = (adj (V i) ** V k) $ \<alpha> $ \<beta> * (adj (V i) ** V k) $ \<alpha>' $ \<beta>'
        * cnj ((adj (V j) ** V k) $ 1 $ 1 * (adj (V j) ** V k) $ 2 $ 2 - (adj (V j) ** V k) $ 1 $ 2 * (adj (V j) ** V k) $ 2 $ 1)" for k
    have "T k = - 1 / 3 * (?u\<^sup>2 * ((cnj (\<psi> k))\<^sup>2 * (Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<alpha>' $ \<beta>')))" if "k \<in> K" for k
    proof -
      from that have k: "k \<noteq> i" "k \<noteq> j" by (simp_all add: K_def)
      have "T k = (cnj (e k i) * cnj (e j k))\<^sup>2 * (Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<alpha>' $ \<beta>')
          * cnj (Z1 k $ 1 $ 1 * Z1 k $ 2 $ 2 - Z1 k $ 1 $ 2 * Z1 k $ 2 $ 1)"
        unfolding T_def ik[OF k(1)] jk[OF k(2)] complex_cnj_mult complex_cnj_diff by algebra
      thus ?thesis unfolding det1[OF k(2)] \<psi>[symmetric] by (simp add: power_mult_distrib)
    qed
    hence 1: "(\<Sum>k\<in>K. T k) = - 1 / 3 * (?u\<^sup>2 * (\<Sum>k\<in>K. (cnj (\<psi> k))\<^sup>2 * (Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<alpha>' $ \<beta>')))"
      unfolding sum_distrib_left by (rule sum.cong[OF refl])
    have 2: "T i = \<delta> \<alpha> \<beta> * \<delta> \<alpha>' \<beta>' * (?u\<^sup>2 * (- 1 / 3))"
    proof -
      have "T i = \<delta> \<alpha> \<beta> * \<delta> \<alpha>' \<beta>' * (?u\<^sup>2 * cnj (Z3 $ 1 $ 1 * Z3 $ 2 $ 2 - Z3 $ 1 $ 2 * Z3 $ 2 $ 1))"
        unfolding T_def iso ji' complex_cnj_mult complex_cnj_diff complex_cnj_cnj by algebra
      thus ?thesis unfolding det3 by simp
    qed
    have 3: "T j = ?u\<^sup>2 * (Z3 $ \<alpha> $ \<beta> * Z3 $ \<alpha>' $ \<beta>')"
      unfolding T_def iso ij' \<delta>1 by (simp add: power2_eq_square)
    have 4: "(\<Sum>k\<in>UNIV. T k) = sgn2 \<beta> \<beta>' * (4 / 3) * (?u\<^sup>2 * (- 1 / 3 * sgn2 \<alpha> \<alpha>'))"
    proof -
      have s: "Z3 $ \<alpha> $ 1 * Z3 $ \<alpha>' $ 2 - Z3 $ \<alpha> $ 2 * Z3 $ \<alpha>' $ 1 = - 1 / 3 * sgn2 \<alpha> \<alpha>'"
        proof -
        have "Z3 $ 2 $ 1 * Z3 $ 1 $ 2 - Z3 $ 2 $ 2 * Z3 $ 1 $ 1 = 1 / 3" using det3 by algebra
        moreover have "Z3 $ a $ 1 * Z3 $ a $ 2 - Z3 $ a $ 2 * Z3 $ a $ 1 = 0" for a by simp
        ultimately show ?thesis
          using exhaust_2[of \<alpha>] exhaust_2[of \<alpha>'] det3 by (elim disjE) (simp_all only: sgn2_def, simp_all)
      qed
      show ?thesis unfolding T_def contraction_four[OF F] r ij' s[symmetric] by algebra
    qed
    have "?u\<^sup>2 * (\<Sum>k\<in>K. (cnj (\<psi> k))\<^sup>2 * (Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<alpha>' $ \<beta>'))
        = ?u\<^sup>2 * (3 * (Z3 $ \<alpha> $ \<beta> * Z3 $ \<alpha>' $ \<beta>') - \<delta> \<alpha> \<beta> * \<delta> \<alpha>' \<beta>' + 4 / 3 * sgn2 \<alpha> \<alpha>' * sgn2 \<beta> \<beta>')"
      using sum_split_two[OF ij, of T, folded K_def, unfolded 1 2 3 4] by (simp add: field_simps)
    thus ?thesis using u0 by simp
  qed
  show "(\<Sum>k\<in>K. cnj (\<psi> k) * (Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<alpha>' $ \<beta>' * of_real (tri_m s n k i j)))
      = of_real (s i j) * (\<delta> \<alpha> \<beta> * \<delta> \<alpha>' \<beta>' + Z3 $ \<alpha> $ \<beta> * Z3 $ \<alpha>' $ \<beta>')
        - 2 * sgn2 \<beta> \<beta>' * (\<delta> \<alpha> 1 * Z3 $ \<alpha>' $ 2 - Z3 $ \<alpha> $ 2 * \<delta> \<alpha>' 1 - \<delta> \<alpha> 2 * Z3 $ \<alpha>' $ 1 + Z3 $ \<alpha> $ 1 * \<delta> \<alpha>' 2)"
  proof -
    define T where "T \<gamma> \<gamma>' k = (adj (V i) ** V k) $ \<alpha> $ \<beta> * (adj (V i) ** V k) $ \<alpha>' $ \<beta>'
        * cnj ((adj (V i) ** V k) $ \<gamma> $ 1 * (adj (V j) ** V k) $ \<gamma>' $ 2 - (adj (V i) ** V k) $ \<gamma> $ 2 * (adj (V j) ** V k) $ \<gamma>' $ 1)" for \<gamma> \<gamma>' k
    have "T 1 2 k - T 2 1 k = - 2 / 3 * (?u * (cnj (\<psi> k) * (Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<alpha>' $ \<beta>' * of_real (tri_m s n k i j))))" if "k \<in> K" for k
    proof -
      from that have k: "k \<noteq> i" "k \<noteq> j" by (simp_all add: K_def)
      let ?M = "Z2 k $ 1 $ 1 * Z1 k $ 2 $ 2 - Z2 k $ 2 $ 1 * Z1 k $ 1 $ 2 - (Z2 k $ 1 $ 2 * Z1 k $ 2 $ 1 - Z2 k $ 2 $ 2 * Z1 k $ 1 $ 1)"
      have "T 1 2 k - T 2 1 k = (e k i * cnj (e k i)) * (cnj (e k i) * cnj (e j k)) * (Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<alpha>' $ \<beta>' * ?M)"
        unfolding T_def ik[OF k(1)] jk[OF k(2)] complex_cnj_mult complex_cnj_diff complex_cnj_cnj c by algebra
      moreover have "?M = of_real (- 2 / 3 * tri_m s n k i j)"
        unfolding Z1_def Z2_def mixed_minor tri_m_def ..
      ultimately show ?thesis unfolding u[OF k(1)] \<psi>[symmetric] by simp
    qed
    hence 1: "(\<Sum>k\<in>K. T 1 2 k - T 2 1 k)
        = - 2 / 3 * (?u * (\<Sum>k\<in>K. cnj (\<psi> k) * (Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<alpha>' $ \<beta>' * of_real (tri_m s n k i j))))"
      unfolding sum_distrib_left by (rule sum.cong[OF refl])
    have tr: "Z3 $ 1 $ 1 + Z3 $ 2 $ 2 = 2 / 3 * of_real (s i j)"
      unfolding Z3_def pauli_mat_entries by (simp add: complex_eq_iff)
    have 2: "T 1 2 i - T 2 1 i = ?u * (\<delta> \<alpha> \<beta> * \<delta> \<alpha>' \<beta>') * (2 / 3 * of_real (s i j))"
      unfolding T_def iso ji' complex_cnj_mult complex_cnj_diff complex_cnj_cnj c \<delta>1 complex_cnj_one complex_cnj_zero tr[symmetric] by algebra
    have 3: "T 1 2 j - T 2 1 j = ?u * (Z3 $ \<alpha> $ \<beta> * Z3 $ \<alpha>' $ \<beta>') * (2 / 3 * of_real (s i j))"
    proof -
      have "T 1 2 j - T 2 1 j = (?u * cnj ?u) * ?u * (Z3 $ \<alpha> $ \<beta> * Z3 $ \<alpha>' $ \<beta>') * (Z3 $ 1 $ 1 + Z3 $ 2 $ 2)"
        unfolding T_def iso ij' complex_cnj_mult complex_cnj_diff c \<delta>1 complex_cnj_one complex_cnj_zero by algebra
      thus ?thesis unfolding u[OF ij] tr by simp
    qed
    have 4: "(\<Sum>k\<in>UNIV. T 1 2 k - T 2 1 k)
        = ?u * (4 / 3 * sgn2 \<beta> \<beta>' * (\<delta> \<alpha> 1 * Z3 $ \<alpha>' $ 2 - Z3 $ \<alpha> $ 2 * \<delta> \<alpha>' 1 - \<delta> \<alpha> 2 * Z3 $ \<alpha>' $ 1 + Z3 $ \<alpha> $ 1 * \<delta> \<alpha>' 2))"
      unfolding T_def sum_subtractf contraction_four[OF F] r ij' iso by algebra
    have "?u * (\<Sum>k\<in>K. cnj (\<psi> k) * (Z2 k $ \<alpha> $ \<beta> * Z2 k $ \<alpha>' $ \<beta>' * of_real (tri_m s n k i j)))
        = ?u * (of_real (s i j) * (\<delta> \<alpha> \<beta> * \<delta> \<alpha>' \<beta>' + Z3 $ \<alpha> $ \<beta> * Z3 $ \<alpha>' $ \<beta>')
        - 2 * sgn2 \<beta> \<beta>' * (\<delta> \<alpha> 1 * Z3 $ \<alpha>' $ 2 - Z3 $ \<alpha> $ 2 * \<delta> \<alpha>' 1 - \<delta> \<alpha> 2 * Z3 $ \<alpha>' $ 1 + Z3 $ \<alpha> $ 1 * \<delta> \<alpha>' 2))"
    proof -
      have E: "x = 3 / 2 * (p + q - w)" if "w = p + q + - 2 / 3 * x" for w p q x :: complex
        unfolding that by algebra
      show ?thesis
        unfolding E[OF sum_split_two[OF ij, of "\<lambda>k. T 1 2 k - T 2 1 k", folded K_def, unfolded 1 2 3 4]] by algebra
    qed
    thus ?thesis using u0 by simp
  qed
qed

end
