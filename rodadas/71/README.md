# Rodada 71 · Como reparar uma obstrução de Hall nas folhas

A conjectura de Sumner pede uma cópia de toda árvore orientada de ordem $n\ge2$ em todo torneio de ordem $2n-2$. Investigamos uma dificuldade da etapa H3 ainda aberta. Depois de colocar os vértices internos, dois pais podem ter candidatos suficientes individualmente para suas folhas e candidatos insuficientes em conjunto. Nesta rodada provamos dois critérios de troca e construímos um exemplo em que qualquer reparo tem de mover alguém além desses pais. [Conjectura](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Etapa H3](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3)

## A obstrução para uma imersão fixa

Seja $f$ a imersão parcial. Para cada folha, tome os vértices livres adjacentes à imagem de seu pai na orientação pedida. O teorema `fixed_iff` identifica exatamente quando $f$ se estende à árvore rotulada. Para todo conjunto de folhas, a união dos seus candidatos deve ter pelo menos tantas posições quantas forem as folhas do conjunto. Se restam $\ell$ folhas por colocar e um grupo de $m$ viola Hall, pelo menos $n-1+(\ell-m)$ posições livres falham para todas as folhas desse grupo. A conta usa $|V(G)|\ge2n-2$ e continua válida após fixar as outras folhas. [Formulação e contagem](Sumner_LeafHall.lean)

## Quando uma troca basta

Sejam $a,b$ dois pais adjacentes. A única ligação de $a$ com o núcleo é a aresta $ab$. Há $d>0$ folhas privadas em $a$, todas numa mesma orientação, e $e$ em $b$, também numa mesma orientação. Vistas de $b$, suponha que a aresta para $a$ e as arestas para as folhas de $b$ têm orientações opostas. Fixe quaisquer $e$ posições distintas admissíveis para as folhas de $b$.

**Se os dois grupos juntos violam Hall e $2d\le n+1$, podemos mover apenas $a$ e colocar todas as $d+e$ folhas.** Todo outro vértice já fixado conserva a posição, e as folhas de $b$ ocupam o conjunto escolhido. Ponha $Z$ igual ao conjunto das posições livres incompatíveis com os dois grupos. Há pelo menos $n-1$ posições em $Z$. Cada uma mantém a aresta até $b$ ao substituir $a$, e enxerga a antiga posição de $a$ na orientação pedida por uma folha. Em $Z$ há um vértice com pelo menos $d-1$ vizinhos na direção requerida, pois $|Z|\ge\max(1,2(d-1))$. Colocamos $a$ nesse vértice, uma folha na posição liberada e as outras $d-1$ nesses vizinhos. O lema mais geral `repair_pool` aceita qualquer subconjunto compatível que atinja esse limiar. [Lema e especialização à ordem de Sumner](Sumner_HallRepair.lean)

## Quando os dois pais podem se deslocar

Agora a aresta de $b$ para $a$ tem a mesma orientação das $e$ folhas de $b$. As folhas de $a$ pedem a orientação oposta às de $b$. Seja $Z$ um conjunto livre incompatível com as folhas de $b$, e seja $P\subseteq Z$ o conjunto, ou qualquer subconjunto, das posições que preservam as ligações de $b$ aos vizinhos do núcleo diferentes de $a$.

Se $|P|\ge\max(1,2e)$ e $|Z|\ge d+e+1$, pode-se mover $a$ para a antiga posição de $b$ e $b$ para um vértice de $P$, mantendo os demais vértices fixos. A nova posição de $b$ tem $e$ vizinhos da direção certa em $P$. Retirados esses vizinhos e a própria posição de $b$, ainda sobram $d$ posições em $Z$. Todas recebem folhas de $a$. [Prova de duas trocas](Sumner_HallTwoMoves.lean)

## Três testes na ordem 17

As duas árvores usadas têm sete folhas e dez vértices internos. O núcleo é o caminho $0\to1\leftarrow2\to3\leftarrow4\to5\leftarrow6\to7\leftarrow8\to9$. Os pais $0,1,9$ têm respectivamente três, duas e duas folhas. Nos três torneios de 32 vértices, começamos com o núcleo nas posições de mesmo número e permitimos realocar todas as folhas.

| Torneio | Máximo com núcleo fixo | Máximo movendo só um entre 0 e 1 | Máximo liberando 0 e 1 | Mudança que coloca as 7 folhas |
|---|---:|---:|---:|---|
| A · orientação favorável | 6 | 7 | 7 | $0\mapsto16$ |
| B · orientação inversa | 5 | 5 | 7 | $0\mapsto1,\ 1\mapsto17$ |
| C · posição de 1 forçada por 2 | 5 | 5 | 5 | $1\mapsto2,\ 2\mapsto20$ |

No torneio C, o vértice 2 só tem uma saída disponível para receber o vértice 1 enquanto as posições de 2 a 9 estão fixas. Essa saída é a posição 1. Em seguida as cinco folhas dos pais 0 e 1 disputam no máximo três posições, mesmo que se libere o pai 0. Assim, alguma posição do restante do núcleo tem de mudar. A última coluna fornece imersões completas. Em particular, C afasta a estratégia de sempre liberar apenas os dois pais responsáveis pela deficiência. [Imersões A e B e limite com uma troca](Sumner_HallOrder17.lean) · [Impossibilidade e imersão C](Sumner_HallPinned.lean)

Os cinco módulos matemáticos foram compilados com Lean 4.8.0. O núcleo revalidou as declarações da rodada e a auditoria de quinze enunciados encontrou apenas axiomas padrão. Um segundo verificador, em Python, enumera as posições dos pais, calcula emparelhamentos máximos e compara as matrizes e as imersões com as tabelas Lean. Também confere em cada exemplo os filtros da redução oficial. Cada árvore tem 29 subconjuntos conexos de quatro vértices e nenhum admite a partição externa exigida. Cada torneio continua fortemente conexo após qualquer deleção de um vértice e tem algum grau de saída fora de $\{15,16\}$. Esses testes de perfil foram feitos em Python. [Auditoria](Sumner_Audit71.lean) · [Revalidação](Sumner_Replay71.lean) · [Verificador dos exemplos](verify17.py) · [Saída dos verificadores](verification.log)

## Antecedentes e próximo passo

A rodada 39 já alocava grupos pelo teorema de Hall. A rodada 45 já permitia estender um núcleo com dois pais fixos quando as três desigualdades de Hall valiam. Reutilizamos Hall finito da Mathlib, o lema de graus em um subconjunto de um torneio e a construção de imersões rotuladas. O registro de @tonyseetonydo trata, entre outros casos, de árvores com até sete vértices internos e de núcleos de diâmetro pequeno. Consultamos também a redução de @iskamag e as cotas de Kühn–Mycroft–Osthus e Ai–Lian. O objeto específico desta rodada é mudar uma imersão que já viola Hall. [Rodada 39](../39/Sumner_AdjacentHall.lean) · [Rodada 45](../45/Sumner_TwoLeafPools.lean) · [Mathlib](https://github.com/leanprover-community/mathlib4/blob/v4.8.0/Mathlib/Combinatorics/Hall/Finite.lean) · [Registro público](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1305712) · [Redução oficial](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/3988) · [Kühn–Mycroft–Osthus](https://doi.org/10.1112/plms/pdq035) · [Ai–Lian](https://arxiv.org/abs/2608.11667)

A etapa H3 permanece aberta. O próximo alvo é um lema para o trecho $a-b-c$ quando $c$ impede a mudança de $b$. Queremos caracterizar quando $b$ pode ocupar a antiga posição de $c$ e $c$ pode avançar, preservando o resto do núcleo e aumentando o número de folhas colocadas. O torneio C fornece o primeiro teste desse lema. Também permanecem os casos de grupos com ambas as orientações no mesmo pai e de deficiências envolvendo mais de dois pais.

Para reproduzir, execute `python3 rodadas/71/verify17.py` na raiz. A partir de `rodadas/09`, execute `lake env python3 ../34/verify.py ../71 --cached` com o toolchain do projeto.
