theory Irreducible_Planes
  imports Three_Systems
begin

section \<open>Planes and irreducible systems\<close>

text \<open>A plane $R$ with the projection $P$ is protected if $PS_1P=\mathbb CP$. We write this with an
orthonormal basis $a,b$ of $R$.\<close>

theorem no_protected_plane:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes ch: "channel A" and irr: "\<not> reducible A" and n: "power_system A 1 \<noteq> power_system A 2" "power_system A 2 \<noteq> UNIV"
    and ab: "cinner a a = 1" "cinner b b = 1" "cinner a b = 0"
  shows "\<exists>X\<in>power_system A 1. cinner a (X *v b) \<noteq> 0 \<or> cinner b (X *v a) \<noteq> 0 \<or> cinner a (X *v a) \<noteq> cinner b (X *v b)"
proof (rule ccontr)
  assume "\<not> ?thesis"
  hence P: "cinner a (X *v b) = 0" "cinner b (X *v a) = 0" "cinner a (X *v a) = cinner b (X *v b)" if "X \<in> power_system A 1" for X using that by blast+
  have a0: "a \<noteq> 0" and b0: "b \<noteq> 0" using ab by auto
  have one: "adj (A i) ** A j \<in> power_system A 1" for i j
    by (rule products_in_first_system)
  have G: "cinner (A i *v u) (A j *v v) = cinner u ((adj (A i) ** A j) *v v)" for i j u v
    using cinner_adj_left[of "adj (A i)" u "A j *v v"] by (simp add: matrix_vector_mul_assoc)
  have E: "cinner (M *v u) (N *v v) = cinner (M *v u') (N *v v')"
    if e: "\<And>i j. cinner (A i *v u) (A j *v v) = cinner (A i *v u') (A j *v v')" and MN: "M \<in> kraus_space A" "N \<in> kraus_space A" for M N u v u' v'
  proof -
    have 1: "cinner (A i *v u) (N *v v) = cinner (A i *v u') (N *v v')" for i
      using MN(2) by (induction rule: kraus_space_induct) (simp_all add: matrix_vector_linear cinner_plus cinner_scale_right e)
    show ?thesis using MN(1) by (induction rule: kraus_space_induct) (simp_all add: matrix_vector_linear cinner_plus cinner_scale_left 1)
  qed
  have sep: "separated A a b"
  proof -
    have "cinner (A i *v a) (A j *v b) = cinner (A i *v 0) (A j *v b)" for i j unfolding G P(1)[OF one] by simp
    from E[OF this] show ?thesis unfolding separated_def by simp
  qed
  have iso: "cinner (M *v a) (M *v a) = cinner (M *v b) (M *v b)" if "M \<in> kraus_space A" for M
    by (rule E[OF _ that that]) (simp only: G P(3)[OF one])
  have main: False if p: "pure_image A p w" and q: "{p, q} = {a, b}" and i: "\<And>M. M \<in> kraus_space A \<Longrightarrow> cinner (M *v q) (M *v q) = cinner (M *v p) (M *v p)" for p q w
  proof -
    obtain w' where w': "\<And>M. M \<in> kraus_space A \<Longrightarrow> M *v q = cinner w (M *v p) *s w'" using isometry_linear_part[OF p ch i] by blast
    have pq: "cinner p p = 1" "cinner q q = 1" "cinner p q = 0"
      using q ab cinner_commute[of a b] by (auto simp: doubleton_eq_iff)
    have "reducible A \<or> complement A 2 = complement A 1 \<or> complement A 2 = {0}"
      by (rule protected_plane[OF ch pq, where l = "\<lambda>M. cinner w (M *v p)" and \<alpha> = w and \<beta> = w'])
        (simp_all add: matrix_vector_linear cinner_plus cinner_scale_right w' pure_imageD(3)[OF p, symmetric])
    thus False using irr n(1)[symmetric] n(2) unfolding complement_eq complement_zero by blast
  qed
  have "(\<exists>w. pure_image A a w) \<or> (\<exists>w. pure_image A b w)" using separated_one_pure[OF ch sep a0 b0] by blast
  thus False
  proof
    assume "\<exists>w. pure_image A a w"
    thus False using main[of a _ b] iso by metis
  next
    assume "\<exists>w. pure_image A b w"
    thus False using main[of b _ a] iso by (metis insert_commute)
  qed
qed

end
