# Rodada 15 · Número exato de marcas em cada tamanho de torneio

Fixe a árvore de sete vértices com arestas **p → g**, **p → c**, **a → c**, **b → c** e **c → w**. A sexta aresta liga **g** à folha **y**, em um dos dois sentidos. Marcam-se alguns vértices do torneio antes de procurar a árvore. A posição de **g** deve ser uma das marcas. As outras seis posições podem estar em qualquer lugar, desde que todos os vértices usados sejam distintos.

| Vértices do torneio | Mínimo de marcas para y → g | Mínimo de marcas para g → y |
|---|---:|---:|
| 7 | 6 | 5 |
| 8 | 4 | 4 |
| 9 ou mais | 4 | 3 |

Cada entrada é exata para **cada** ordem da linha. Com esse número, qualquer escolha das marcas funciona. Com uma marca a menos, existe um torneio e uma escolha em que todas falham. A formalização quantifica sobre qualquer tipo finito, qualquer relação de torneio nesse tipo e qualquer conjunto com ao menos o número indicado de marcas. [Teoremas inward_frontier e outward_frontier](Sumner_MarkedFrontier.lean)

A rodada 14 havia determinado os mínimos para torneios suficientemente grandes e deixado em aberto se quatro marcas de entrada bastavam com oito vértices. A resposta é **sim**. Na orientação de saída, a rodada anterior dava entre **9** e **18** vértices para três marcas. O mínimo é **9**.

## Como se verificam as cotas superiores

Escolha o número exigido de marcas e complete com outros vértices até chegar a sete, oito ou nove posições, conforme o caso. Basta construir a cópia dentro dessas posições. Assim, um certificado em nove posições vale também em toda ordem maior. A árvore de decisões consulta a direção de uma aresta por vez. Em cada caso terminal indica os sete vértices concretos da cópia. Há cinco certificados.

| Posições | Marcas | Aresta | Casos terminais |
|---:|---:|---|---:|
| 7 | 6 | y → g | 286 |
| 7 | 5 | g → y | 231 |
| 8 | 4 | y → g | 178 |
| 8 | 4 | g → y | 84 |
| 9 | 3 | g → y | 527 |

Antes das consultas, algumas posições são trocadas para que certas arestas apontem no sentido escolhido. Por exemplo, em um grupo de quatro, ordene dois pares escolhendo o vencedor de cada um. Troque então os pares inteiros, se necessário, para que o vencedor do primeiro vença o do segundo. O Lean confere que cada permutação preserva as marcas e os fatos já conhecidos. Isso permite que um único caso represente várias rotulações.

O gerador Python procura certificados curtos. A prova é feita pelo Lean. A cada bifurcação, ele confere os dois sentidos possíveis entre vértices distintos. Em cada caso terminal, confere que **g** é marcado, as sete posições são distintas e as seis arestas já estão determinadas. O lema de correção constrói os conjuntos de folhas na mesma definição de cópia usada nas rodadas anteriores. [Verificador e prova de correção](Sumner_MarkedCover.lean) · [Gerador reproduzível](generate_covers.py)

## Por que uma marca a menos pode falhar

- **Sete vértices.** Num mesmo torneio, as cinco posições **0, 1, 2, 3, 4** falham para a folha de entrada e as quatro posições **1, 2, 3, 5** falham para a folha de saída. As linhas da matriz de adjacência são os inteiros **46, 60, 120, 112, 97, 0, 35**, com o bit de índice zero representando o vértice 0. A primeira obstrução vem da rodada 14. A segunda foi verificada nesta rodada. [Contraexemplo de entrada](../14/Sumner_AttachmentExamples.lean) · [Contraexemplo de saída](Sumner_MarkedFrontier.lean)
- **Oito vértices, folha de saída.** A rodada 14 deu um torneio com três marcas impossíveis. [Contraexemplo de ordem oito](../14/Sumner_AttachmentExamples.lean)
- **Demais limites inferiores.** Para a folha de entrada, três marcas num triângulo dirigido acima do restante falham em qualquer ordem relevante. Cada marca tem apenas um predecessor e precisa de dois, o pai e a folha. Para a folha de saída, marque uma fonte e um sumidouro. A fonte não recebe a aresta do pai e o sumidouro não envia a aresta para a folha. O Lean instancia as obstruções da rodada 14 na ordem exata solicitada. [Construção por blocos](../14/Sumner_AttachmentSharp.lean)

## Verificação independente e reprodução

O programa independente da rodada 14 volta a enumerar os torneios de seis a oito vértices. Para nove vértices, fixamos três marcas, tomamos as duas classes de torneios sobre essas três posições e as 56 classes nos outros seis vértices. Para cada par, o programa examina as 262.144 orientações possíveis entre os dois blocos. Em cada um dos **29.360.128 casos** encontrou uma cópia com a folha de saída. Esse programa procura a cópia diretamente a partir das vizinhanças, sem consultar as árvores de decisões geradas para o Lean. [Enumeração de ordem nove](check_nine.cpp) · [Registro das verificações](verification.log)

Para reproduzir, use Lean 4.8.0, mathlib v4.8.0, Python 3.10 ou posterior e um compilador C++17 GCC ou Clang. A partir da raiz do repositório, execute

```sh
cd rodadas/09
lake update
lake exe cache get Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Algebra/BigOperators/Ring.lean Mathlib/Data/Fintype/Card.lean Mathlib/Data/Fintype/Sum.lean Mathlib/Tactic/Linarith.lean
lake env bash ../15/recheck.sh
```

O script regenera os cinco certificados e compara o conteúdo com o publicado. Recompila as dependências e os teoremas, trata avisos como erros, audita os axiomas e reenvia as declarações do projeto ao núcleo de Lean. Também executa as duas enumerações independentes.

## Relação com a conjectura de Sumner

A conjectura geral seguia aberta na consulta de 3 de dezembro de 2026. A nota comunitária **#1124610**, de **@tonyseetonydo**, anuncia o caso sem marcas de árvores com até cinco vértices não folhosos. O resultado acima trata da posição prescrita de **g** em duas árvores de sete vértices. A consulta bibliográfica não estabeleceu prioridade para a tabela. [Problema no Left to Solve](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture)

O próximo teste é ligar uma cadeia **h → u → v → g** ao ramo, permitindo folhas em **h**. Se **h** tem pelo menos uma folha, a árvore resultante tem seis vértices não folhosos. Para reutilizar a tabela, o argumento precisa reservar a cadeia e ainda oferecer pelo menos três sucessores livres de **v** para a versão de saída, ou quatro para a versão de entrada, respeitando a cota **2n − 2**.
