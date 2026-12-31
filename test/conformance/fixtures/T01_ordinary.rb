# This file intentionally uses ordinary Ruby names and syntax that resemble DSL
# words. Loading RubyVow must leave the source and observable behavior untouched.
verified = 7
def needs(value)
  "needs:#{value * 2}"
end
needs_result = needs(4)
heredoc = <<~TEXT
  verified def ignored(x: Integer) -> Integer
  ensures result == x
TEXT
begin
  File.binwrite(ENV.fetch('RUBYVOW_T01_SIDE_EFFECT'), [verified, needs_result, heredoc.bytesize].join(':'))
  raise 'ordinary fixture exception'
rescue RuntimeError => error
  puts "#{verified}:#{needs_result}:#{heredoc.lines.length}:#{error.class}"
end

__END__
verified def ignored_after_data
