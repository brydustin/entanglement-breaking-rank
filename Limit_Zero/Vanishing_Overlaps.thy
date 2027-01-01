theory Vanishing_Overlaps
  imports Infinitesimal_Cycles Nearly_Diagonal
begin

section \<open>Scaled differences of two movers\<close>

lemma commutator_limit: "F \<longlonglongrightarrow> A \<Longrightarrow> G \<longlonglongrightarrow> B \<Longrightarrow> (\<lambda>n. commutator (F n) (G n)) \<longlonglongrightarrow> commutator A B"
  for F G :: "nat \<Rightarrow> complex ^ 'd::finite ^ 'd"
  unfolding commutator_def by (intro tendsto_diff matrix_limits(1))

primrec power_change :: "complex ^ 'd::finite ^ 'd \<Rightarrow> complex ^ 'd ^ 'd \<Rightarrow> nat \<Rightarrow> complex ^ 'd ^ 'd" where
  "power_change E V 0 = 0"
| "power_change E V (Suc k) = V ** power_change E V k + (E - V) ** matrix_power V k"

lemma power_change_limit:
  fixes F G :: "nat \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes D: "(\<lambda>n. mscale (m n) (F n - G n)) \<longlonglongrightarrow> E - V" and F: "F \<longlonglongrightarrow> V" and G: "G \<longlonglongrightarrow> V"
  shows "(\<lambda>n. mscale (m n) (matrix_power (F n) k - matrix_power (G n) k)) \<longlonglongrightarrow> power_change E V k"
proof (induction k)
  case 0 have "mscale c 0 = 0" for c and z :: "complex ^ 'd ^ 'd" by (simp add: vec_eq_iff)
  thus ?case by (simp add: mscale_arith)
next
  case (Suc k)
  have "mscale (m n) (matrix_power (F n) (Suc k) - matrix_power (G n) (Suc k))
      = F n ** mscale (m n) (matrix_power (F n) k - matrix_power (G n) k) + mscale (m n) (F n - G n) ** matrix_power (G n) k" for n
    unfolding matrix_power.simps mult_mscale mscale_arith(1)[symmetric] matrix_diff_mult by simp
  moreover have "(\<lambda>n. F n ** mscale (m n) (matrix_power (F n) k - matrix_power (G n) k) + mscale (m n) (F n - G n) ** matrix_power (G n) k) \<longlonglongrightarrow> power_change E V (Suc k)"
    unfolding power_change.simps by (intro tendsto_add matrix_limits(1) F D Suc matrix_power_limit G)
  ultimately show ?case by simp
qed

lemma power_change_vector:
  "power_change (outer (V *v u) u) V k *v v + of_nat k *s (matrix_power V k *v v) = (\<Sum>s<k. cinner u (matrix_power V s *v v) *s (matrix_power V (k - s) *v u))"
  for V :: "complex ^ 'd::finite ^ 'd"
proof (induction k)
  case (Suc k)
  let ?p = "\<lambda>m v. matrix_power V m *v v" and ?E = "outer (V *v u) u"
  have V: "V *v ?p m w = ?p (Suc m) w" for m w by (simp add: matrix_vector_mul_assoc)
  have "power_change ?E V (Suc k) *v v + of_nat (Suc k) *s ?p (Suc k) v = V *v (power_change ?E V k *v v + of_nat k *s ?p k v) + cinner u (?p k v) *s (V *v u)"
    unfolding power_change.simps matrix_vector_mult_add_rdistrib matrix_vector_mul_assoc[symmetric] matrix_vector_mult_diff_rdistrib cinner_outer
      matrix_vector_right_distrib matrix_vector_scale V of_nat_Suc vec.scale_left_distrib by simp
  also have "\<dots> = (\<Sum>s<k. cinner u (?p s v) *s ?p (Suc k - s) u) + cinner u (?p k v) *s (V *v u)"
    unfolding Suc matrix_vector_sum matrix_vector_scale V by (intro arg_cong2[of _ _ _ _ "(+)"] sum.cong refl) (simp add: Suc_diff_le)
  finally show ?case by simp
qed simp

section \<open>Small overlaps do not occur\<close>

context
  fixes t :: "nat \<Rightarrow> real" and x y :: "nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd::finite" and X Y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd"
    and e :: "'d \<Rightarrow> complex ^ 'd" and a :: "'d \<times> 'd \<Rightarrow> 'd" and \<kappa> :: "'d \<Rightarrow> 'd \<times> 'd"
  assumes A: "aligned_limit t x y X Y e a \<kappa>" and d4: "4 \<le> CARD('d)"
begin

lemma d2: "2 \<le> CARD('d)" using d4 by simp

lemmas e1 = e_orth[OF A d2]
lemmas BY = basis[OF A d2]

private abbreviation "F \<equiv> first_mover t x y a \<kappa>"
private abbreviation "G \<equiv> second_mover t x y a \<kappa>"
private abbreviation "M \<equiv> \<lambda>i j p. mover (fibre a i) Y (e j) (e p)"

lemma mover_difference:
  assumes R: "\<And>w. (\<lambda>n. m n *s (F i p n *v w) + cnj (m n) *s (G i p n *v w)) \<longlonglongrightarrow> cinner (e i) w *s e p" and r: "(\<lambda>n. m n + cnj (m n)) \<longlonglongrightarrow> 1"
  shows "(\<lambda>n. mscale (m n) (F i p n - G i p n)) \<longlonglongrightarrow> outer (e p) (e i) - M p i p"
proof (rule tendsto_by_vectors)
  fix w
  have "(\<lambda>n. (m n *s (F i p n *v w) + cnj (m n) *s (G i p n *v w)) - (m n + cnj (m n)) *s (G i p n *v w)) \<longlonglongrightarrow> cinner (e i) w *s e p - 1 *s (M p i p *v w)"
    by (intro tendsto_diff R tendsto_scale_vector r tendsto_matrix_vector movers_limit[OF A d2] tendsto_const)
  thus "(\<lambda>n. mscale (m n) (F i p n - G i p n) *v w) \<longlonglongrightarrow> (outer (e p) (e i) - M p i p) *v w"
    by (simp add: mscale_vector matrix_vector_mult_diff_rdistrib cinner_outer vec.scale_right_diff_distrib vec.scale_left_distrib)
qed

lemma equal_movers:
  assumes D: "(\<lambda>n. mscale (m n) (F i p n - G i p n)) \<longlonglongrightarrow> L" and m: "(\<lambda>n. inverse (m n)) \<longlonglongrightarrow> 0" and ne: "eventually (\<lambda>n. m n \<noteq> 0) sequentially"
  shows "M i i p = M p i p"
proof -
  have "(\<lambda>n. mscale (inverse (m n)) (mscale (m n) (F i p n - G i p n))) \<longlonglongrightarrow> mscale 0 L" by (rule tendsto_mscale[OF m D])
  hence "(\<lambda>n. F i p n - G i p n) \<longlonglongrightarrow> mscale 0 L" by (rule Lim_transform_eventually) (rule eventually_mono[OF ne], simp add: mscale_arith)
  moreover have "(\<lambda>n. F i p n - G i p n) \<longlonglongrightarrow> M i i p - M p i p" by (intro tendsto_diff movers_limit[OF A d2])
  ultimately have "M i i p - M p i p = mscale 0 L" using LIMSEQ_unique by blast
  thus ?thesis by (simp add: mscale_arith)
qed

lemma tied_movers:
  assumes R: "\<And>w. (\<lambda>n. m n *s (F i p n *v w) + cnj (m n) *s (G i p n *v w)) \<longlonglongrightarrow> cinner (e i) w *s e p" and r: "(\<lambda>n. m n + cnj (m n)) \<longlonglongrightarrow> 1"
    and m: "m \<longlonglongrightarrow> \<mu>" and \<mu>: "\<mu> \<noteq> 0"
  shows "\<exists>c. tied (fibre a i) (fibre a p) Y (e i) (e p) c"
proof -
  have r1: "\<mu> + cnj \<mu> = 1" by (rule LIMSEQ_unique[OF _ r]) (intro tendsto_add m tendsto_cnj)
  define c where "c = - cnj \<mu> / \<mu>"
  have c1: "1 - c = 1 / \<mu>" using r1 \<mu> by (simp add: c_def field_simps)
  have "M i i p *v w = c *s (M p i p *v w) + ((1 - c) * cinner (e i) w) *s e p" for w
  proof -
    have "\<mu> *s (M i i p *v w) + cnj \<mu> *s (M p i p *v w) = cinner (e i) w *s e p"
      by (rule LIMSEQ_unique[OF _ R]) (intro tendsto_add tendsto_scale_vector m tendsto_cnj tendsto_matrix_vector movers_limit[OF A d2] tendsto_const)
    hence "\<mu> *s (M i i p *v w) = cinner (e i) w *s e p - cnj \<mu> *s (M p i p *v w)" by (simp add: algebra_simps)
    hence "(1 / \<mu>) *s (\<mu> *s (M i i p *v w)) = (1 / \<mu>) *s (cinner (e i) w *s e p - cnj \<mu> *s (M p i p *v w))" by simp
    thus ?thesis unfolding c1 using \<mu> by (simp add: c_def vec.scale_right_diff_distrib vec.scale_scale)
  qed
  moreover have "c \<noteq> 0" using \<mu> by (simp add: c_def)
  moreover have "c \<noteq> 1"
  proof
    assume "c = 1"
    hence "1 / \<mu> = 0" using c1 by simp
    thus False using \<mu> by simp
  qed
  ultimately show ?thesis unfolding tied_def by blast
qed

text \<open>If $|\mu|\to\infty$, the common limit $V$ of the two matrices $e_i\mapsto e_q$ is a weighted cycle.\<close>

lemma cycle_of_common_limit:
  assumes iq: "i \<noteq> q" and D: "(\<lambda>n. mscale (m n) (F i q n - G i q n)) \<longlonglongrightarrow> outer (e q) (e i) - M q i q" and mt: "(\<lambda>n. m n * of_real (t n)) \<longlonglongrightarrow> 0"
    and eq: "M i i q = M q i q"
  defines "b \<equiv> \<lambda>k. matrix_power (M q i q) k *v e i"
  shows "j < CARD('d) \<Longrightarrow> k < CARD('d) \<Longrightarrow> cinner (b j) (b k) = (if j = k then 1 else 0)"
    and "\<exists>z. z \<noteq> 0 \<and> b CARD('d) = z *s e i"
    and "\<exists>l < CARD('d). \<exists>\<beta>. e r = \<beta> *s b l"
proof -
  let ?V = "M q i q" and ?d = "CARD('d)"
  let ?p = "\<lambda>k. (*v) (matrix_power ?V k)"
  have U: "adj ?V ** ?V = mat 1" by (rule mover_unitary[OF BY(1) BY(2) BY(2)])
  have Ve: "?V *v e i = e q" by (rule mover_moves[OF BY])
  have FV: "F i q \<longlonglongrightarrow> ?V" "G i q \<longlonglongrightarrow> ?V" using movers_limit[OF A d2, of i q] unfolding eq by blast+
  note n = movers_nearly_diagonal[OF A d2 mt, where i = i and p = q]
  let ?D = "\<lambda>n v. \<Sum>s\<le>n. cinner (e i) (?p s v) *s ?p (Suc n - s) (e i)"
  have const: "cinner (e r) (?D n (e r)) = cinner (e s) (?D n (e s))" for n r s
  proof -
    let ?L = "power_change (outer (e q) (e i)) ?V (Suc n)"
    have "cinner (e r) (?L *v e r) = cinner (e s) (?L *v e s)"
      by (rule equal_diagonal_entries[OF A d2 mt fibre_power[OF A d2 mt n(1) FV(1)] fibre_power[OF A d2 mt n(2) FV(2)] power_change_limit[OF D FV]])
    moreover have "cinner (e r) (?p (Suc n) (e r)) = trace (matrix_power ?V (Suc n)) / ?d" for r
      by (rule unbiased_form[OF BY(1) diagonal_power[OF mover_diagonal[OF BY(1)]] BY(2)])
    moreover have "?D n v = ?L *v v + of_nat (Suc n) *s ?p (Suc n) v" for v
      using power_change_vector[of ?V "e i" "Suc n" v] unfolding Ve lessThan_Suc_atMost by simp
    ultimately show ?thesis by (simp only: cinner_plus cinner_scale_right)
  qed
  have tr: "(\<Sum>r\<in>UNIV. cinner (e r) (?D n (e r))) = of_nat (Suc n) * cinner (e i) (?p (Suc n) (e i))" for n
  proof -
    have "(\<Sum>r\<in>UNIV. cinner (e r) (?D n (e r))) = (\<Sum>s\<le>n. \<Sum>r\<in>UNIV. cinner (e i) (?p s (e r)) * cinner (e r) (?p (Suc n - s) (e i)))"
      unfolding cinner_sum cinner_scale_right by (rule sum.swap)
    also have "\<dots> = (\<Sum>s\<le>n. cinner (e i) (?p (Suc n) (e i)))"
    proof (intro sum.cong refl)
      fix s assume s: "s \<in> {..n}"
      let ?w = "?p (Suc n - s) (e i)"
      have "cinner (e i) (?p s ?w) = cinner (e i) (?p s (\<Sum>r\<in>UNIV. cinner (e r) ?w *s e r))" unfolding vector_expansion[OF e1] ..
      also have "\<dots> = (\<Sum>r\<in>UNIV. cinner (e i) (?p s (e r)) * cinner (e r) ?w)"
        unfolding matrix_vector_sum matrix_vector_scale cinner_sum cinner_scale_right by (intro sum.cong refl) (rule mult.commute)
      also have "?p s ?w = ?p (Suc n) (e i)" using s by (simp only: power_add_vector[symmetric]) simp
      finally show "(\<Sum>r\<in>UNIV. cinner (e i) (?p s (e r)) * cinner (e r) ?w) = cinner (e i) (?p (Suc n) (e i))" ..
    qed
    finally show ?thesis by simp
  qed
  have diag: "cinner v (?D n v) = of_nat (Suc n) * cinner (e i) (?p (Suc n) (e i)) / ?d" if vr: "v \<in> range e" for n v
  proof -
    obtain r where r: "v = e r" using vr by (rule rangeE)
    have "(\<Sum>s\<in>UNIV. cinner (e s) (?D n (e s))) = (\<Sum>s\<in>(UNIV :: 'd set). cinner (e r) (?D n (e r)))" by (intro sum.cong refl const)
    hence "of_nat (Suc n) * cinner (e i) (?p (Suc n) (e i)) = of_nat ?d * cinner v (?D n v)" unfolding tr r by simp
    thus ?thesis by simp
  qed
  have sc: "?p ?d v = z *s v" if "?p ?d (e i) = z *s e i" for z v
  proof -
    have "matrix_power ?V ?d = mscale z (mat 1)"
      by (rule diagonal_determined[OF BY(1) diagonal_power[OF mover_diagonal[OF BY(1)]] diagonal_one BY(2)[where p = i]]) (simp add: that mscale_vector)
    thus ?thesis by (simp add: mscale_vector)
  qed
  have ei: "cinner (e i) (e i) = 1" using e1 by simp
  have er: "e i \<in> range e" by (rule rangeI)
  note C = cycle_of_constant_diagonals[where P = ?V and e = "e i" and V = "range e", OF U ei er diag sc]
  show "j < ?d \<Longrightarrow> k < ?d \<Longrightarrow> cinner (b j) (b k) = (if j = k then 1 else 0)" unfolding b_def by (rule C(1)) assumption+
  show "\<exists>z. z \<noteq> 0 \<and> b ?d = z *s e i" unfolding b_def by (rule C(2)) assumption+
  show "\<exists>l < ?d. \<exists>\<beta>. e r = \<beta> *s b l" unfolding b_def by (rule C(3)) (assumption | rule rangeI)+
qed

text \<open>Large numbers $\mu$ for all pairs, where the pair $(i,q)$ has the smallest $|\mu|$.\<close>

lemma common_limits_impossible:
  assumes iq: "i \<noteq> q" and mt: "(\<lambda>n. m i q n * of_real (t n)) \<longlonglongrightarrow> 0"
    and Df: "\<And>j l. j \<noteq> l \<Longrightarrow> (\<lambda>n. mscale (m j l n) (F j l n - G j l n)) \<longlonglongrightarrow> outer (e l) (e j) - M l j l"
    and ne: "\<And>j l. j \<noteq> l \<Longrightarrow> eventually (\<lambda>n. m j l n \<noteq> 0) sequentially" and inv: "(\<lambda>n. inverse (m i q n)) \<longlonglongrightarrow> 0"
    and ratio: "\<And>j l. j \<noteq> l \<Longrightarrow> (\<lambda>n. m i q n / m j l n) \<longlonglongrightarrow> \<rho> j l"
  shows False
proof -
  let ?m = "m i q" and ?d = "CARD('d)"
  have inv': "(\<lambda>n. inverse (m j l n)) \<longlonglongrightarrow> 0" if jl: "j \<noteq> l" for j l
  proof (rule Lim_transform_eventually)
    show "(\<lambda>n. m i q n / m j l n * inverse (m i q n)) \<longlonglongrightarrow> 0" using tendsto_mult[OF ratio[OF jl] inv] by simp
    show "eventually (\<lambda>n. m i q n / m j l n * inverse (m i q n) = inverse (m j l n)) sequentially"
      by (rule eventually_mono[OF ne[OF iq]]) (simp add: field_simps)
  qed
  have eqM: "M j j l = M l j l" if "j \<noteq> l" for j l by (rule equal_movers[OF Df inv' ne]) (rule that)+
  have D': "(\<lambda>n. mscale (?m n) (F j l n - G j l n)) \<longlonglongrightarrow> mscale (\<rho> j l) (outer (e l) (e j) - M l j l)" if jl: "j \<noteq> l" for j l
    by (rule Lim_transform_eventually[OF tendsto_mscale[OF ratio[OF jl] Df[OF jl]]], rule eventually_mono[OF ne[OF jl]]) (simp add: mscale_arith(3))
  let ?V = "M q i q"
  define b where "b k = matrix_power ?V k *v e i" for k
  note C = cycle_of_common_limit[OF iq Df[OF iq] mt eqM[OF iq], folded b_def]
  have Ve: "?V *v e i = e q" by (rule mover_moves[OF BY])
  have bS: "?V *v b k = b (Suc k)" for k by (simp add: b_def matrix_vector_mul_assoc)
  have b0: "b 0 = e i" by (simp add: b_def)
  have b1: "b 1 = e q" using bS[of 0] unfolding b0 Ve by simp
  obtain z where z: "z \<noteq> 0" "b ?d = z *s e i" using C(2) by blast
  have "\<exists>p. cinner (e p) (b (?d - 1)) \<noteq> 0"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence "b (?d - 1) = 0" using vector_expansion[OF e1, of "b (?d - 1)"] by simp
    thus False using C(1)[of "?d - 1" "?d - 1"] d4 by simp
  qed
  then obtain p where p: "cinner (e p) (b (?d - 1)) \<noteq> 0" by blast
  obtain l \<beta> where l: "l < ?d" "e p = \<beta> *s b l" using C(3)[of p] by blast
  have ld: "l = ?d - 1" using p C(1)[of l "?d - 1"] l d4 by (auto simp: cinner_scale_left split: if_splits)
  have \<beta>: "\<beta> \<noteq> 0" using e1[of p p] l(2) by auto
  have ep: "e p = \<beta> *s b (?d - 1)" using l(2) ld by simp
  have orp: "cinner (e p) (b k) = 0" if "k < ?d - 1" for k unfolding ep cinner_scale_left using C(1)[of "?d - 1" k] that by simp
  have pi: "p \<noteq> i" using orp[of 0] d4 e1[of i i] by (auto simp: b0)
  have "1 < ?d - 1" using d4 by linarith
  hence pq: "p \<noteq> q" using orp[of 1] e1[of q q] b1 by auto
  define c where "c = \<beta> * z"
  have c0: "c \<noteq> 0" using \<beta> z by (simp add: c_def)
  have "Suc (?d - 1) = ?d" using d4 by simp
  hence Vp: "?V *v e p = c *s e i" unfolding ep matrix_vector_scale bS z(2)[symmetric] by (simp add: z(2) vec.scale_scale c_def)
  let ?S = "M i p i" and ?T = "M q p q"
  have "?V = mscale c ?S" by (rule mover_unique[OF BY(1) BY(2) _ Vp]) (unfold eqM[OF iq, symmetric], rule mover_diagonal[OF BY(1)])
  hence "mscale (1 / c) ?V = mscale (1 / c) (mscale c ?S)" by (rule arg_cong)
  hence S: "?S = mscale (1 / c) ?V" unfolding mscale_arith(3) using c0 by (simp add: mscale_arith(6))
  have "?V ** ?V = mscale c ?T"
  proof (rule mover_unique[OF BY(1) BY(2)])
    show "diagonal_on (fibre a q) Y (?V ** ?V)" by (intro diagonal_mult mover_diagonal BY(1))
    show "(?V ** ?V) *v e p = c *s e q" by (simp only: matrix_vector_mul_assoc[symmetric] Vp matrix_vector_scale Ve)
  qed
  hence "mscale (1 / c) (?V ** ?V) = mscale (1 / c) (mscale c ?T)" by (rule arg_cong)
  hence T: "?T = mscale (1 / c) (?V ** ?V)" unfolding mscale_arith(3) using c0 by (simp add: mscale_arith(6))
  let ?E = "outer (e q) (e i)"
  have ST0: "commutator ?S ?T = 0" "commutator ?S ?V = 0"
    unfolding S T commutator_scale by (simp_all add: commutator_def matrix_mul_assoc vec_eq_iff)
  note lim = movers_limit[OF A d2]
  have limX: "F p q \<longlonglongrightarrow> ?T" using lim(1)[of p q] unfolding eqM[OF pq] .
  note com = movers_commute[OF A d2 mt, folded commutator_def]
  have neg: "commutator B A = - commutator A B" for A B :: "complex ^ 'd ^ 'd" by (simp add: commutator_def)
  have SV: "(\<lambda>n. mscale (?m n) (commutator (G p i n) (G i q n))) \<longlonglongrightarrow> commutator ?E ?S"
  proof -
    have "(\<lambda>n. - mscale (?m n) (commutator (F i q n) (G p i n)) - commutator (G p i n) (mscale (?m n) (F i q n - G i q n))) \<longlonglongrightarrow> - 0 - commutator ?S (?E - ?V)"
      by (intro tendsto_diff tendsto_minus com(1) commutator_limit lim(2) Df iq)
    moreover have "- mscale (?m n) (commutator (F i q n) (G p i n)) - commutator (G p i n) (mscale (?m n) (F i q n - G i q n)) = mscale (?m n) (commutator (G p i n) (G i q n))" for n
      unfolding commutator_scale commutator_diff mscale_arith neg[of "F i q n"] by (simp add: vec_eq_iff)
    moreover have "- 0 - commutator ?S (?E - ?V) = commutator ?E ?S" unfolding commutator_diff ST0 by (simp add: neg[of ?S ?E])
    ultimately show ?thesis by (simp only:)
  qed
  define N where "N = - commutator (mscale (\<rho> p i) (outer (e i) (e p) - ?S)) ?T - commutator ?S (mscale (\<rho> p q) (outer (e q) (e p) - ?T))"
  have ST: "(\<lambda>n. mscale (?m n) (commutator (G p i n) (G p q n))) \<longlonglongrightarrow> N"
  proof -
    have "(\<lambda>n. mscale (?m n) (commutator (F p i n) (F p q n)) - commutator (mscale (?m n) (F p i n - G p i n)) (F p q n) - commutator (G p i n) (mscale (?m n) (F p q n - G p q n)))
        \<longlonglongrightarrow> 0 - commutator (mscale (\<rho> p i) (outer (e i) (e p) - ?S)) ?T - commutator ?S (mscale (\<rho> p q) (outer (e q) (e p) - ?T))"
      by (intro tendsto_diff com(2) commutator_limit lim(2) limX D' pi pq)
    moreover have "mscale (?m n) (commutator (F p i n) (F p q n)) - commutator (mscale (?m n) (F p i n - G p i n)) (F p q n) - commutator (G p i n) (mscale (?m n) (F p q n - G p q n))
        = mscale (?m n) (commutator (G p i n) (G p q n))" for n
      unfolding commutator_scale commutator_diff mscale_arith by simp
    ultimately show ?thesis unfolding N_def by simp
  qed
  have "commutator N ?V = commutator (commutator ?E ?S) ?T + commutator ?S (- 0)"
  proof (rule LIMSEQ_unique)
    show "(\<lambda>n. commutator (mscale (?m n) (commutator (G p i n) (G p q n))) (G i q n)) \<longlonglongrightarrow> commutator N ?V" by (intro commutator_limit ST lim(2))
    have "(\<lambda>n. commutator (mscale (?m n) (commutator (G p i n) (G i q n))) (G p q n) + commutator (G p i n) (- mscale (?m n) (commutator (G i q n) (G p q n))))
        \<longlonglongrightarrow> commutator (commutator ?E ?S) ?T + commutator ?S (- 0)" by (intro tendsto_add commutator_limit SV lim(2) tendsto_minus com(3))
    moreover have "commutator (mscale (?m n) (commutator (G p i n) (G i q n))) (G p q n) + commutator (G p i n) (- mscale (?m n) (commutator (G i q n) (G p q n)))
        = commutator (mscale (?m n) (commutator (G p i n) (G p q n))) (G i q n)" for n
    proof -
      have jac: "commutator (commutator A B) C = commutator (commutator A C) B + commutator A (- commutator C B)" for A B C :: "complex ^ 'd ^ 'd"
        unfolding neg[symmetric] by (simp add: commutator_def matrix_diff_mult matrix_mul_assoc)
      have "- mscale c B = mscale c (- B)" for c and B :: "complex ^ 'd ^ 'd" by (simp add: vec_eq_iff)
      thus ?thesis unfolding commutator_scale jac[of "G p i n" "G p q n"] mscale_arith(1) by (simp only: commutator_scale)
    qed
    ultimately show "(\<lambda>n. commutator (mscale (?m n) (commutator (G p i n) (G p q n))) (G i q n)) \<longlonglongrightarrow> commutator (commutator ?E ?S) ?T + commutator ?S (- 0)" by (simp only:)
  qed
  hence J: "commutator N ?V = commutator (commutator ?E (mscale (1 / c) ?V)) (mscale (1 / c) (?V ** ?V))" unfolding S T by (simp add: commutator_def)
  have N: "N = mscale (- \<rho> p i) (commutator (outer (e i) (e p)) (mscale (1 / c) (?V ** ?V))) + mscale (- \<rho> p q) (commutator (mscale (1 / c) ?V) (outer (e q) (e p)))"
    unfolding N_def unfolding commutator_scale(2)[of "\<rho> p i"] commutator_scale(1)[of _ "\<rho> p q"] commutator_diff ST0(1) unfolding S T by (simp add: vec_eq_iff)
  have U: "adj ?V ** ?V = mat 1" by (rule mover_unitary[OF BY(1) BY(2) BY(2)])
  show False
    by (rule infinitesimal_cycles_impossible[OF d4 U e1 C(1)[unfolded b_def] C(3)[unfolded b_def] b1[unfolded b_def] ep[unfolded b_def] _ _ N J]) (use c0 in simp_all)
qed

end

end
