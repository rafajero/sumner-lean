# Rodada 80 · Falhas direcionais de Hall em Sumner

O alvo permanece a conjectura de que todo torneio de ordem $2n-2$ contém cada árvore orientada de ordem $n$, para $n\ge2$. Investigamos a hipótese residual [H3](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3) da redução do [problema principal](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture). Os teoremas desta rodada descrevem colocações de um núcleo e quatro instâncias de H3. A existência de uma colocação completa para toda instância de H3 permanece aberta.

## Uma direção de falha e caminhos entre destinos

Fixe uma colocação do núcleo, de ordem $h$, e um pai $q$ com $a$ folhas de saída e $b$ de entrada. Escreva $\ell$ para o total de folhas e $k\le\ell$ para o número que se quer colocar. Para a imagem atual do pai, $A,B$ são os conjuntos de vizinhos de saída e entrada dentre as posições livres, e $O$ é o quadro de candidatos das folhas dos outros pais. Escreva $r(O)$ para o máximo de folhas que admitem imagens distintas e $O-X$ para a exclusão das colunas de $X$. Os testes direcionais da R78 têm valores

$$
s_+=|A|+b+r(O-A),\qquad s_-=|B|+a+r(O-B).
$$

1. Para $A\cap B=\varnothing$, vale $r(O)\le r(O-A)+r(O-B)$. Se $k\le |A\cup B|$ e $k\le a+b+r(O)$, uma colocação legal deixa de comportar $k$ folhas exatamente quando um dos dois valores é menor que $k$ e o outro é pelo menos $k$. Pode-se tomar $k=m+1$ para procurar melhora sobre um máximo local $m$.
2. Mantenha todos os outros vértices do núcleo fixos. Se a saída falha em $z$ e a entrada em $w$, seja $M$ o conjunto de posições disponíveis $v$ com $w\to v\to z$. Na ordem de Sumner, $|M|\ge h+a+b-1$. Mais precisamente, sejam $r_z,r_w$ os dois postos residuais dos testes que falham, e $\delta_z=k-s_+(z),\delta_w=k-s_-(w)$. Então

$$
|M|\ \ge\ h+a+b-1+2(\ell-k)+r_z+r_w+(\delta_z-1)+(\delta_w-1).
$$

A sala deixada pelos outros $h-1$ vértices tem $n+\ell-1$ posições. Fora de $z,w$, cada posição pertence a $A_z$, a $B_w$ ou a $M$. A contagem dispensa a hipótese de legalidade dos destinos. Nos exemplos abaixo os dois destinos são legais.

[Provas gerais, incluindo o critério de deficiência para emparelhamentos parciais](Sumner_DirectedHall.lean)

## Quatro testes da estratégia em H3

Usamos a árvore da R77, com 17 vértices, núcleo de ordem 9 e oito folhas. O pai terminal 0 tem dois filhos de saída e um de entrada. Sua única aresta com o restante do núcleo vem de 1. Em cada torneio de ordem 32, até mesmo após a exclusão de um vértice, toda parte não trivial dos sobreviventes recebe uma aresta do exterior. Isto é certificado por dois conjuntos disjuntos de vértices, cada um fortemente conexo e com arestas nos dois sentidos para cada vértice exterior. Os demais requisitos da árvore foram demonstrados na [rodada 77](../77/Sumner_DoubleProfile.lean).

| Torneio | Destinos legais de 0, incluindo o inicial | Máximo de folhas nesses destinos, na ordem indicada | Consequência |
|---|---|---|---|
| 0 | 0, 9, 10, 11 | 7, 6, 7, 7 | Há 22 intermediários entre 10 e 9. Só 0 e 11 são legais e ambos ficam em sete. |
| 1 | 0, 9, 10, 11, 15 | 7, 6, 7, 7, 8 | A única aresta invertida é $15\to1$, que passa a $1\to15$. O intermediário 15 acomoda oito folhas. |
| 2 | 0, 9, 10 | 7, 7, 7 | A única falha é de saída nos três destinos. Nenhum subconjunto de folhas é deficiente em todos. |
| 3 | 0, 9, 10 | 7, 7, 7 | As duas folhas de saída de 0 formam um conjunto deficiente nos três destinos. A hipótese de conectividade de H3 continua satisfeita. |

Nos dois primeiros, $k=8,\;r_z=r_w=5,\;\delta_z=2,\;\delta_w=1$. A cota reforçada dá exatamente 22. No torneio 2, os únicos grupos deficientes em 9 são $\{0,1,3\}$ e $\{0,1,3,4\}$. Em 10 o único é $\{0,1,4\}$. Aqui as etiquetas 0 a 7 indexam as folhas, correspondendo aos vértices 9 a 16 da árvore.

Nos quatro modelos há uma cópia completa que desloca, no máximo, o pai e seu vizinho no núcleo. Assim, estes são contraexemplos a afirmações sobre um só pai com os demais fixos. Eles não abrangem a hipótese adicional de escolher um núcleo de posto máximo entre **todas** as colocações. Uma condição suficiente que sobrevive à análise da testemunha comum é que exista um quadro de posto menor que $k$ contendo todas as linhas correspondentes em todos os destinos.

[Dados dos quatro torneios e certificados](Sumner_DirectionData.lean) · [Cortes e cópias completas](Sumner_DirectionProfile.lean) · [Ligação com o quadro de candidatos e certificados de posto](Sumner_DirectionBoards.lean) · [Contraexemplos formais](Sumner_DirectionExamples.lean)

## Verificação e continuidade

Os cinco módulos compilaram com Lean 4.8.0. A auditoria dos 26 teoremas públicos encontrou apenas axiomas-padrão de Lean e Mathlib (propext, Classical.choice e Quot.sound). O kernel revalidou 118 declarações lógicas.

O teste independente em Python calculou os quatro postos de cada uma das 15 colocações legais dos novos torneios e examinou todos os 256 grupos de folhas em cada colocação. Na família da R72 foram examinadas 38.860 colocações legais dos pais terminais, com alvo até sete folhas, nos 1.943 torneios que satisfazem os filtros de H3. Todas as 7.043 falhas com capacidade global suficiente foram de saída. Na árvore mista da R77, todas as 72 mudanças legais dos pais terminais nos dois torneios anteriores comportam oito folhas.

Foram consultados os registros públicos de Sumner e de H3, as rodadas anteriores, o [teorema finito de Hall da Mathlib](https://github.com/leanprover-community/mathlib4/blob/v4.8.0/Mathlib/Combinatorics/Hall/Finite.lean) e o [resultado de Kühn, Mycroft e Osthus para ordens suficientemente grandes](https://doi.org/10.1112/plms/pdq035). A caracterização por deficiência e os argumentos de cobertura são aplicações de emparelhamentos clássicos. Os resultados específicos da rodada são a comparação dos destinos na estratégia da R78 e os quatro testes explícitos. A consulta não pretende estabelecer prioridade bibliográfica.

O próximo passo é permitir a mudança conjunta do pai terminal e do seu vizinho. Nos exemplos 0, 2 e 3 esse segundo movimento permite ultrapassar o máximo de sete da troca isolada. No caso geral, a questão é se uma colocação que maximiza o número de folhas entre todos os núcleos pode manter a deficiência sob todas essas trocas.

Para reproduzir com o ambiente Lean 4.8.0 do projeto e as dependências anteriores já compiladas:

```sh
python rodadas/34/verify.py rodadas/80 --cached
python rodadas/80/verify_directions.py
```

[Auditoria de axiomas](Sumner_Audit80.lean) · [Revalidação pelo kernel](Sumner_Replay80.lean) · [Verificação independente](verify_directions.py) · [Registro de execução](verification.log)
