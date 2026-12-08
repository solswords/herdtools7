func main() => integer
begin
    var count: integer = 0;
    repeat
        count = count + 1;
    until count == 1 looplimit 2;
    return count;
end;
