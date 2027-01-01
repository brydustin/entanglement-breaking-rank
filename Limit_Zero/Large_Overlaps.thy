theory Large_Overlaps
  imports Vanishing_Overlaps
begin

section \<open>The overlaps are not $o(\sqrt{|t|})$\<close>

lemma half_small_subsequence: "half_small t f \<Longrightarrow> strict_mono r \<Longrightarrow> half_small (\<lambda>n. t (r n)) (\<lambda>n. f (r n))"
  unfolding half_small_def by (rule subsequence_limit)

lemma aligned_limit_subsequence:
  assumes A: "aligned_limit t x y X Y e a \<kappa>" and r: "strict_mono r"
  shows "aligned_limit (\<lambda>n. t (r n)) (\<lambda>n. x (r n)) (\<lambda>n. y (r n)) X Y e a \<kappa>"
  using A zero_limit_subsequence[OF _ r] half_small_subsequence[OF _ r] unfolding aligned_limit_def by blast

theorem aligned_limit_impossible:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes A: "aligned_limit t x y X Y e a \<kappa>" and d: "4 \<le> CARD('d)"
  shows False
proof -
  have d2: "2 \<le> CARD('d)" using d by simp
  let ?F = "first_mover t x y a \<kappa>" and ?G = "second_mover t x y a \<kappa>"
  define P where "P j l m \<longleftrightarrow> (\<lambda>n. m n * of_real (t n)) \<longlonglongrightarrow> 0 \<and> (\<lambda>n. m n + cnj (m n)) \<longlonglongrightarrow> 1 \<and>
    (\<forall>w. (\<lambda>n. m n *s (?F j l n *v w) + cnj (m n) *s (?G j l n *v w)) \<longlonglongrightarrow> cinner (e j) w *s e l)" for j l and m :: "nat \<Rightarrow> complex"
  define m where "m j l = (SOME m. P j l m)" for j l
  have m: "P j l (m j l)" if "j \<noteq> l" for j l
  proof -
    have "\<exists>m. P j l m" unfolding P_def by (rule scaled_movers[OF A d2 that])
    thus ?thesis unfolding m_def by (rule someI_ex)
  qed
  define I where "I = {jl :: 'd \<times> 'd. fst jl \<noteq> snd jl}"
  define \<mu> where "\<mu> n jl = m (fst jl) (snd jl) n" for n jl
  obtain u v :: 'd where "u \<noteq> v" using two_elements[OF d2] by blast
  hence I: "finite I" "I \<noteq> {}" by (auto simp: I_def)
  have "\<exists>k\<in>I. \<forall>jl\<in>I. cmod (\<mu> n k) \<le> cmod (\<mu> n jl)" for n using ex_min_if_finite[of "(\<lambda>jl. cmod (\<mu> n jl)) ` I"] I by (auto simp: not_less)
  then obtain k where k: "\<And>n. k n \<in> I" "\<And>n jl. jl \<in> I \<Longrightarrow> cmod (\<mu> n (k n)) \<le> cmod (\<mu> n jl)" by metis
  obtain r1 k0 where r1: "strict_mono (r1 :: nat \<Rightarrow> nat)" "\<And>n. k (r1 n) = k0" using constant_subsequence[of k] by blast
  define i q where "i = fst k0" and "q = snd k0"
  have k0: "k0 = (i, q)" and iq: "i \<noteq> q" using k(1)[of "r1 0"] unfolding r1(2) by (simp_all add: i_def q_def I_def)
  define H1 where "H1 n jl = (if jl \<in> I then \<mu> (r1 n) k0 / \<mu> (r1 n) jl else 0)" for n jl
  define H2 where "H2 n jl = (if cmod (inverse (\<mu> (r1 n) jl)) \<le> 4 then inverse (\<mu> (r1 n) jl) else 0)" for n jl
  have b1: "norm (H1 n jl) \<le> 4" for n jl
  proof (cases "jl \<in> I")
    case True
    have "cmod (\<mu> (r1 n) k0) / cmod (\<mu> (r1 n) jl) \<le> 1" using k(2)[OF True, of "r1 n"] unfolding r1(2) by (simp add: divide_le_eq_1)
    thus ?thesis using True by (simp add: H1_def norm_divide)
  qed (simp add: H1_def)
  have b2: "norm (H2 n jl) \<le> 4" for n jl by (simp add: H2_def)
  obtain r2 h1 h2 where r2: "strict_mono r2" and h1: "\<And>jl. (\<lambda>n. H1 (r2 n) jl) \<longlonglongrightarrow> h1 jl" and h2: "\<And>jl. (\<lambda>n. H2 (r2 n) jl) \<longlonglongrightarrow> h2 jl"
    using convergent_subsequences[of H1 4 H2, OF b1 b2] by blast
  define r where "r n = r1 (r2 n)" for n
  have r: "strict_mono r" using r1(1) r2 unfolding r_def strict_mono_def by blast
  note A' = aligned_limit_subsequence[OF A r]
  let ?F' = "first_mover (\<lambda>n. t (r n)) (\<lambda>n. x (r n)) (\<lambda>n. y (r n)) a \<kappa>" and ?G' = "second_mover (\<lambda>n. t (r n)) (\<lambda>n. x (r n)) (\<lambda>n. y (r n)) a \<kappa>"
  have FG: "?F' j l n = ?F j l (r n)" "?G' j l n = ?G j l (r n)" for j l n by (simp_all add: first_mover_def second_mover_def)
  define m' where "m' j l n = m j l (r n)" for j l n
  have mt: "(\<lambda>n. m' j l n * of_real (t (r n))) \<longlonglongrightarrow> 0" and m1: "(\<lambda>n. m' j l n + cnj (m' j l n)) \<longlonglongrightarrow> 1"
    and R: "(\<lambda>n. m' j l n *s (?F' j l n *v w) + cnj (m' j l n) *s (?G' j l n *v w)) \<longlonglongrightarrow> cinner (e j) w *s e l" if jl: "j \<noteq> l" for j l w
    unfolding m'_def FG by (rule subsequence_limit[OF _ r], use m[OF jl] in \<open>simp add: P_def\<close>)+
  have low: "eventually (\<lambda>n. 1 / 4 < cmod (m' j l n)) sequentially" if jl: "j \<noteq> l" for j l
  proof -
    have "eventually (\<lambda>n. 1 / 2 < cmod (m' j l n + cnj (m' j l n))) sequentially" by (rule order_tendstoD(1)[OF tendsto_norm[OF m1[OF jl]]]) simp
    thus ?thesis
    proof (rule eventually_mono)
      fix n assume "1 / 2 < cmod (m' j l n + cnj (m' j l n))"
      moreover have "cmod (m' j l n + cnj (m' j l n)) \<le> cmod (m' j l n) + cmod (m' j l n)" using norm_triangle_ineq[of "m' j l n" "cnj (m' j l n)"] by simp
      ultimately show "1 / 4 < cmod (m' j l n)" by linarith
    qed
  qed
  have ne: "eventually (\<lambda>n. m' j l n \<noteq> 0) sequentially" if "j \<noteq> l" for j l by (rule eventually_mono[OF low[OF that]]) auto
  have inv: "(\<lambda>n. inverse (m' j l n)) \<longlonglongrightarrow> h2 (j, l)" if jl: "j \<noteq> l" for j l
  proof (rule Lim_transform_eventually[OF h2])
    show "eventually (\<lambda>n. H2 (r2 n) (j, l) = inverse (m' j l n)) sequentially"
    proof (rule eventually_mono[OF low[OF jl]])
      fix n assume h: "1 / 4 < cmod (m' j l n)"
      have "inverse (cmod (m' j l n)) \<le> inverse (1 / 4)" by (rule le_imp_inverse_le) (use h in simp_all)
      hence "cmod (inverse (m' j l n)) \<le> 4" by (simp add: norm_inverse)
      thus "H2 (r2 n) (j, l) = inverse (m' j l n)" by (simp add: H2_def \<mu>_def m'_def r_def)
    qed
  qed
  have ratio: "(\<lambda>n. m' i q n / m' j l n) \<longlonglongrightarrow> h1 (j, l)" if jl: "j \<noteq> l" for j l
    using h1[of "(j, l)"] jl unfolding H1_def k0 by (simp add: I_def \<mu>_def m'_def r_def)
  note Df = mover_difference[OF A' d R m1]
  note B = basis[OF A d2] and e1 = e_orth[OF A d2]
  show False
  proof (cases "h2 (i, q) = 0")
    case True
    show False by (rule common_limits_impossible[OF A' d iq mt[OF iq] Df ne _ ratio]) (use inv[OF iq] True in simp_all)
  next
    case False
    have T: "\<exists>c. tied (fibre a j) (fibre a l) Y (e j) (e l) c" if jl: "j \<noteq> l" and h: "h2 (j, l) \<noteq> 0" for j l
    proof (rule tied_movers[OF A' d R[OF jl] m1[OF jl]])
      show "m' j l \<longlonglongrightarrow> inverse (h2 (j, l))" using tendsto_inverse[OF inv[OF jl] h] by simp
      show "inverse (h2 (j, l)) \<noteq> 0" using h by simp
    qed
    obtain c where c: "tied (fibre a i) (fibre a q) Y (e i) (e q) c" using T[OF iq False] by blast
    have "\<exists>c. agree_off (fibre a j) (fibre a l) Y (e j) (e l) c" if jl: "j \<noteq> l" for j l
    proof (cases "h2 (j, l) = 0")
      case True
      have "mover (fibre a j) Y (e j) (e l) = mover (fibre a l) Y (e j) (e l)"
        by (rule equal_movers[OF A' d Df[OF jl jl] _ ne[OF jl]]) (use inv[OF jl] True in simp)
      thus ?thesis unfolding agree_off_def by (intro exI[of _ 1]) simp
    next
      case False
      thus ?thesis using T[OF jl] tied_iff_agree_off by blast
    qed
    thus False by (rule tied_pair_impossible[OF d B e1 c])
  qed
qed

text \<open>Phases that tend to $1$ and make the overlaps with the representatives nonnegative.\<close>

lemma aligned_limit_exists:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite" and e :: "'d \<Rightarrow> complex ^ 'd"
  assumes Z: "zero_limit t x y X Y" and d: "2 \<le> CARD('d)" and e: "\<And>i p. cinner (e i) (e p) = (if i = p then 1 else 0)"
    and X: "\<And>k. X k = e (a k)" and small: "\<And>j l. a j \<noteq> a l \<Longrightarrow> half_small t (\<lambda>n. cinner (x n j) (x n l))"
  shows "\<exists>x' y' \<kappa>. aligned_limit t x' y' X Y e a \<kappa>"
proof -
  note D = zero_limitD[OF Z]
  have "\<exists>k. a k = i" for i using nonempty_basis[OF limit_basis_facts(1)[OF Z d e X], of i] unfolding fibre_def by blast
  then obtain \<kappa> where \<kappa>: "\<And>i. a (\<kappa> i) = i" by metis
  define z where "z n k = cinner (x n (\<kappa> (a k))) (x n k)" for n k
  define c where "c n k = (if z n k = 0 then 1 else cnj (z n k) / of_real (cmod (z n k)))" for n k
  have c1: "cmod (c n k) = 1" for n k by (simp add: c_def norm_divide)
  have cz: "c n k * z n k = of_real (cmod (z n k))" for n k
  proof (cases "z n k = 0")
    case False
    have "cnj (z n k) * z n k = of_real (cmod (z n k)) * of_real (cmod (z n k))" using complex_norm_square[of "z n k"] by (simp add: power2_eq_square mult.commute)
    thus ?thesis using False by (simp add: c_def)
  qed (simp add: c_def)
  have zl: "(\<lambda>n. z n k) \<longlonglongrightarrow> 1" for k
    using tendsto_cinner[OF D(6)[of "\<kappa> (a k)"] D(6)[of k]] unfolding z_def X \<kappa> by (simp add: e)
  have cl: "(\<lambda>n. c n k) \<longlonglongrightarrow> 1" for k
  proof (rule Lim_transform_eventually)
    have "(\<lambda>n. cnj (z n k) / of_real (cmod (z n k))) \<longlonglongrightarrow> cnj 1 / of_real (cmod 1)" by (intro tendsto_divide tendsto_cnj tendsto_of_real tendsto_norm zl) simp
    thus "(\<lambda>n. cnj (z n k) / of_real (cmod (z n k))) \<longlonglongrightarrow> 1" by simp
    show "eventually (\<lambda>n. cnj (z n k) / of_real (cmod (z n k)) = c n k) sequentially"
      by (rule eventually_mono[OF tendsto_imp_eventually_ne[OF zl]]) (simp_all add: c_def)
  qed
  have ck: "c n (\<kappa> i) = 1" for n i
  proof -
    have "z n (\<kappa> i) = 1" unfolding z_def \<kappa> by (rule normal_decompositionD(1)[OF D(1)])
    thus ?thesis by (simp add: c_def)
  qed
  define x' where "x' n k = c n k *s x n k" for n k
  define y' where "y' n k = c n k *s y n k" for n k
  have "normal_decomposition (t n) (x' n) (y' n)" for n
    using normal_decomposition_phases[OF D(1)[of n], of "c n"] c1 unfolding x'_def y'_def by blast
  moreover have "(\<lambda>n. x' n k) \<longlonglongrightarrow> X k" "(\<lambda>n. y' n k) \<longlonglongrightarrow> Y k" for k
    using tendsto_scale_vector[OF cl D(6)] tendsto_scale_vector[OF cl D(7)] unfolding x'_def y'_def by simp_all
  ultimately have Z': "zero_limit t x' y' X Y" unfolding zero_limit_def using D(2-5) by blast
  have "\<exists>r\<ge>0. cinner (x' n (\<kappa> (a k))) (x' n k) = of_real r" for n k
    by (rule exI[of _ "cmod (z n k)"]) (simp add: x'_def ck cinner_scale_right cz[unfolded z_def] z_def)
  moreover have "half_small t (\<lambda>n. cinner (x' n j) (x' n l))" if "a j \<noteq> a l" for j l
    using small[OF that] unfolding half_small_def x'_def cinner_scale_left cinner_scale_right norm_mult complex_mod_cnj c1 by simp
  ultimately have "aligned_limit t x' y' X Y e a \<kappa>" unfolding aligned_limit_def using Z' e X \<kappa> by blast
  thus ?thesis by blast
qed

text \<open>Part (c): all $x_k$ belong to one orthonormal basis, up to phases, and $A_n^2/t_n\to0$ along a subsequence.\<close>

theorem limit_without_small_overlaps:
  fixes X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite" and e :: "'d \<Rightarrow> complex ^ 'd"
  assumes Z: "zero_limit t x y X Y" and d: "4 \<le> CARD('d)" and e: "\<And>i p. cinner (e i) (e p) = (if i = p then 1 else 0)"
    and X: "\<And>k. \<exists>i c. X k = c *s e i" and r: "strict_mono r"
    and small: "\<And>j l. cinner (X j) (X l) = 0 \<Longrightarrow> (\<lambda>n. (cmod (cinner (x (r n) j) (x (r n) l)))\<^sup>2 / t (r n)) \<longlonglongrightarrow> 0"
  shows False
proof -
  have d2: "2 \<le> CARD('d)" using d by simp
  obtain a c where a: "\<And>k. X k = c k *s e (a k)" using X by metis
  note Zr = zero_limit_subsequence[OF Z r]
  have cn: "cnj (c k) * c k = 1" for k using zero_limit_relations(1)[OF Z d2, of k] unfolding a by (simp add: cinner_scale_left cinner_scale_right e mult.commute)
  have c1: "cmod (c k) = 1" for k
  proof -
    have "complex_of_real ((cmod (c k))\<^sup>2) = 1" using cn[of k] complex_norm_square[of "c k"] by (simp add: mult.commute)
    hence "(cmod (c k))\<^sup>2 = 1" by (simp only: of_real_eq_1_iff)
    thus ?thesis using norm_ge_zero[of "c k"] by (auto simp: power2_eq_1_iff)
  qed
  have Z': "zero_limit (\<lambda>n. t (r n)) (\<lambda>n k. cnj (c k) *s x (r n) k) (\<lambda>n k. cnj (c k) *s y (r n) k) (\<lambda>k. e (a k)) (\<lambda>k. cnj (c k) *s Y k)"
    using zero_limit_phases[OF Zr, of "\<lambda>k. cnj (c k)"] c1 cn by (simp add: a vec.scale_scale)
  have s: "half_small (\<lambda>n. t (r n)) (\<lambda>n. cinner (cnj (c j) *s x (r n) j) (cnj (c l) *s x (r n) l))" if "a j \<noteq> a l" for j l
  proof -
    have "cinner (X j) (X l) = 0" using that by (simp add: a cinner_scale_left cinner_scale_right e)
    from small[OF this] show ?thesis unfolding half_small_def cinner_scale_left cinner_scale_right norm_mult complex_mod_cnj c1 by simp
  qed
  obtain x' y' \<kappa> where "aligned_limit (\<lambda>n. t (r n)) x' y' (\<lambda>k. e (a k)) (\<lambda>k. cnj (c k) *s Y k) e a \<kappa>"
    using aligned_limit_exists[OF Z' d2 e refl s] by blast
  thus False by (rule aligned_limit_impossible[OF _ d])
qed

end
