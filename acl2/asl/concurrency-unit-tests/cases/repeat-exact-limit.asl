func probe(x: integer) => boolean
begin
    let seen = x;
    return seen == 2;
end;

func main() => integer
begin
    var count: integer = 0;
    repeat
        count = count + 1;
    until probe(count) looplimit 2;
    return count;
end;
